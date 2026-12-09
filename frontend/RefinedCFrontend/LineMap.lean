/-!
# RefinedCFrontend.LineMap — the preprocessed-line inversion

RefinedC's `register_loc` prints `Cerb_location.to_cartesian_raw`: the line of the LEXING position, i.e. the line in
the PREPROCESSED file the C lexer read (`cerb_position.ml`: `to_file_lexing pos).pos_lnum`), with the file name of
the SOURCE (`Cerb_position.file` = `source_file`). cerberus-lean's Cabs JSON carries `Cerb_position.line` = the
SOURCE line (`cabs_json.ml json_of_pos`), so the preprocessed line is recovered by inverting the lexer's line map.

The lexer (`parsers/c/c_lexer.mll`): on a line `# N "file" …` at preprocessed line `l` it adds `(l ↦ (file, N))`
when `N > 0` (`offset_location`: `LineMap.add lexbuf.lex_curr_p.pos_lnum (pos_fname, pos_lnum)` before `new_line`,
so the key is the marker's own line); `LineMap.lookup k` finds the greatest marker line `l < k` and answers
`(file, N + (k - l - 1))`; below the first marker the answer is `(init_file, k)`. Hence the inverse of `(f, s)`: for
each marker `(l, (f, N))` with `s ≥ N`, the line `k = l + 1 + (s - N)` provided no marker lies in `(l, k)` (i.e.
`k` is below the next marker line); several preimages (an unguarded double include) are a finding, reported by the
caller; the first is used.
-/

namespace RefinedCFrontend.LineMap

/-- A `# N "file"` marker at preprocessed line `line` (1-based). -/
structure Marker where
  line : Nat
  file : String
  srcLine : Nat
  deriving Repr, Inhabited

structure LineMap where
  /-- in increasing `line` order -/
  markers : Array Marker
  /-- the number of lines of the preprocessed text -/
  total : Nat
  /-- `LineMap.init file`: the file name positions carry below the first marker -/
  initFile : String
  /-- the preprocessed lines themselves (line `k` is `lines[k-1]`), for the disambiguation of `resolve` -/
  lines : Array String

/-- The lexer's `hash` rule: `#`, one space, `0` or a decimal constant, one space, `"`, the file (no `\012`, tab or
`"`), `"`, anything to the end of the line. -/
def parseMarker (s : String) : Option (String × Nat) := Id.run do
  let cs := s.toList
  match cs with
  | '#' :: ' ' :: rest =>
    let digits := rest.takeWhile Char.isDigit
    let rest := rest.dropWhile Char.isDigit
    if digits.isEmpty then return none
    match rest with
    | ' ' :: '"' :: rest =>
      let file := rest.takeWhile (fun c => c != '"' && c != '\t' && c != '\x0c')
      let rest := rest.dropWhile (fun c => c != '"' && c != '\t' && c != '\x0c')
      match rest with
      | '"' :: _ =>
        match (String.ofList digits).toNat? with
        | some n => return some (String.ofList file, n)
        | none => return none
      | _ => return none
    | _ => return none
  | _ => return none

/-- `Cerb_wrapper.cpp_lines`: `String.split_on_char '\n'` of `Pipeline.cpp`'s text, which is the `input_line` lines
of the preprocessor joined by `\n` (no trailing newline), so a final newline of the saved text yields no empty last
line. -/
def cppLines (text : String) : List String :=
  let ls := text.splitOn "\n"
  if text.endsWith "\n" then ls.dropLast else ls

/-- Build the map from the preprocessed text's lines. -/
def build (lines : List String) (initFile : String) : LineMap := Id.run do
  let mut markers : Array Marker := #[]
  let mut i := 0
  for s in lines do
    i := i + 1
    match parseMarker s with
    | some (file, n) => if n > 0 then markers := markers.push { line := i, file, srcLine := n }
    | none => pure ()
  return { markers, total := lines.length, initFile, lines := lines.toArray }

/-- `LineMap.lookup k` (the lexer's direction): `(file, source line)` of preprocessed line `k`. -/
def lookup (lm : LineMap) (k : Nat) : String × Nat := Id.run do
  let mut best : Option Marker := none
  for m in lm.markers do
    if m.line < k then best := some m
  match best with
  | none => (lm.initFile, k)
  | some m => (m.file, m.srcLine + (k - m.line - 1))

/-- All preprocessed lines whose lookup is `(file, srcLine)`, in increasing order. -/
def preimages (lm : LineMap) (file : String) (srcLine : Nat) : List Nat := Id.run do
  let mut out : Array Nat := #[]
  let n := lm.markers.size
  -- below the first marker: lines 1 .. (first marker line - 1) map to (initFile, k)
  let firstLine := if h : 0 < n then lm.markers[0].line else lm.total + 1
  if file == lm.initFile && srcLine ≥ 1 && srcLine < firstLine then out := out.push srcLine
  for i in [0:n] do
    let m := lm.markers[i]!
    if m.file == file && srcLine ≥ m.srcLine then
      let k := m.line + 1 + (srcLine - m.srcLine)
      let nextLine := if i + 1 < n then lm.markers[i+1]!.line else lm.total + 1
      if k < nextLine then out := out.push k
  return out.toList

def lineText (lm : LineMap) (k : Nat) : String := (lm.lines[k - 1]?).getD ""

/-- A `#` line (a marker or a `#pragma`) is consumed by the lexer's `hash` rule: no token lies on it. -/
def isDirective (s : String) : Bool := s.startsWith "#"

def isBlankByte (b : UInt8) : Bool := b == 32 || b == 9 || b == 13 || b == 12

/-- The token boundaries (byte offsets) of one preprocessed line, by a small C tokeniser: blanks skipped, `//` ends
the line, `/* */` skipped, string and character literals (with escapes and an `L`/`u`/`U`/`u8` prefix), identifiers,
pp-numbers, and the longest punctuator of C11 plus `[[`, `]]`, `::`. Returns `(starts, ends)`. -/
def tokenBoundaries (s : String) : List Nat × List Nat := Id.run do
  let b := s.toUTF8
  let n := b.size
  let at_ (i : Nat) : UInt8 := b[i]?.getD 0
  let isIdentStart (c : UInt8) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95 || c ≥ 128
  let isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
  let isIdentChar (c : UInt8) : Bool := isIdentStart c || isDigit c
  let mut starts : Array Nat := #[]
  let mut ends : Array Nat := #[]
  let mut i := 0
  let mut stop := false
  while i < n && !stop do
    let c := at_ i
    if isBlankByte c then i := i + 1
    else if c == 47 && at_ (i + 1) == 47 then stop := true           -- `//`
    else if c == 47 && at_ (i + 1) == 42 then                        -- `/*`
      let mut j := i + 2
      let mut found := false
      while j + 1 < n && !found do
        if at_ j == 42 && at_ (j + 1) == 47 then found := true else j := j + 1
      if found then i := j + 2 else stop := true
    else
      let start := i
      let mut j := i
      let litFrom (k : Nat) (q : UInt8) : Nat := Id.run do
        let mut m := k + 1
        let mut done_ := false
        while m < n && !done_ do
          let d := at_ m
          if d == 92 then m := m + 2
          else if d == q then m := m + 1; done_ := true
          else m := m + 1
        return min m n
      if c == 34 || c == 39 then j := litFrom i c
      else if isIdentStart c then
        j := i + 1
        while j < n && isIdentChar (at_ j) do j := j + 1
        let ident := String.fromUTF8! (b.extract i j)
        if (ident == "L" || ident == "u" || ident == "U" || ident == "u8") && (at_ j == 34 || at_ j == 39) then
          j := litFrom j (at_ j)
      else if isDigit c || (c == 46 && isDigit (at_ (i + 1))) then
        j := i + 1
        while j < n && (isIdentChar (at_ j) || at_ j == 46
            || ((at_ j == 43 || at_ j == 45) && (at_ (j - 1) == 101 || at_ (j - 1) == 69 || at_ (j - 1) == 112 || at_ (j - 1) == 80))) do
          j := j + 1
      else
        let three := String.fromUTF8! (b.extract i (min n (i + 3)))
        let two := String.fromUTF8! (b.extract i (min n (i + 2)))
        if ["...", "<<=", ">>="].contains three then j := i + 3
        else if ["->", "++", "--", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "*=", "/=", "%=", "+=", "-=", "&=", "^=", "|=", "##", "[[", "]]", "::"].contains two then j := i + 2
        else j := i + 1
      starts := starts.push start
      ends := ends.push j
      i := j
  return (starts.toList, ends.toList)

/-- Choose among the preimages of a position (several only where a macro expanding to `_Pragma`s makes gcc repeat
the marker of ONE source line before each of several preprocessed lines): a `#` line carries no token; the 1-based
byte column must lie within the line; a start position must be a token start on the line, an end position
(exclusive) a token end (`strong`); failing that, any token boundary (`weak`: a labeled statement's start is the
previous token's end); failing that, a line the column fits (`fits`). A region's end is never before its start:
`notBefore` (the start's resolved line and 0-based column) excludes the earlier candidates. A position lies within
its enclosing construct's region: `within` (the enclosing statement's or expression's resolved region) is a TIE-BREAK
among the candidates of the same kind, never a filter (a desugarer-made location may lie outside). A candidate that
fits no rule is reported as ambiguous. Returns the choice and whether it stayed ambiguous. -/
def resolve (lm : LineMap) (cands : List Nat) (col : Nat) (isEnd : Bool) (notBefore : Option (Nat × Nat) := none)
    (within : Option ((Nat × Nat) × (Nat × Nat)) := none) : Option Nat × Bool :=
  let c0 := col - 1
  let inside (k : Nat) : Bool := match within with
    | none => true
    | some ((l1, c1), (l2, c2)) => (l1 < k || (l1 == k && c1 ≤ c0)) && (k < l2 || (k == l2 && c0 ≤ c2))
  let cands := match notBefore with
    | none => cands
    | some (l0, cc0) => cands.filter fun k => k > l0 || (k == l0 && c0 ≥ cc0)
  let fits := cands.filter fun k =>
    let s := lineText lm k
    !isDirective s && c0 ≤ s.utf8ByteSize
  let bounds := fits.map fun k => (k, tokenBoundaries (lineText lm k))
  let strong := (bounds.filter fun (_, (st, en)) => if isEnd then en.contains c0 else st.contains c0).map (·.1)
  let weak := (bounds.filter fun (_, (st, en)) => st.contains c0 || en.contains c0).map (·.1)
  -- the kind level is the first non-empty of strong / weak / fits; within it a unique candidate is the choice, else
  -- the enclosing region decides among them (a tie-break within the level), else it is ambiguous; a candidate that
  -- fits no rule is never accepted silently
  let level := if !strong.isEmpty then strong else if !weak.isEmpty then weak else fits
  match level with
  | [k] => (some k, false)
  | [] => (cands.head?, !cands.isEmpty)
  | ks =>
    match ks.filter inside with
    | [k] => (some k, false)
    | k :: _ => (some k, true)
    | [] => (ks.head?, true)

end RefinedCFrontend.LineMap
