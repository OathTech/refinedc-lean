/-!
# RefinedCFrontend.OCaml.Format — OCaml 4.14.2's `Format` pretty-printing engine, transcribed

`coq_pp.ml` writes every generated file through `Format.fprintf` on `formatter_of_buffer` (`write`, coq_pp.ml:1495), so
the line breaks of the oracle are decisions of this engine: Oppen-style boxes (`@[<v n>`, `@[<hov n>`, `@[`), break hints
(`@;`, `@ `), the margin 78, the maximum indentation 68 (`pp_min_space_left` 10), the "fits" collapse of a box whose
size is known to fit, and the forced break when a box would open beyond `max_indent`. Token sizes are BYTE lengths
(`String.length`), so `×`, `≤`, `∅`, `◁ₗ` count their UTF-8 bytes. Source: `lib/ocaml/format.ml` of the opam
switch upstream's output was generated with, transcribed function by function under the names of the original; tabulation
boxes and semantic tags (unused by the frontend) are omitted.

The format-string sugar is spelled out at each call site of the printer: a literal piece is `str`, `@;` and `@ ` are
`brk 1 0`, `@,` is `brk 0 0`, `@;<n m>` is `brk n m`, `@[<v n>` is `openVbox n`, `@[<hov n>` is `openHovbox n`, `@[` is
`openBox 0`, `@]` is `closeBox`, `@.` is `printNewline` (flush with a trailing newline), `@@` is the literal `@`, `%%` the
literal `%`, `%S` is `camlString`, `%i` `camlInt`; a `\n` inside a format string is a TEXT token of size 1 (OCaml's
`pp_print_string` does not special-case it), reproduced by `str "\n"`.

SPDX-License-Identifier: LGPL-2.1-only WITH OCaml-LGPL-linking-exception
Transcribed from `stdlib/format.ml` of OCaml 4.14.2 (by Pierre Weis, projet Cristal, INRIA Rocquencourt), Copyright 1996 Institut National de Recherche en Informatique et en
Automatique; this Lean text Copyright 2026 Oath Technologies. Licence text: `docs/licenses/OCaml-LICENSE.txt`.
-/

namespace RefinedCFrontend.OCaml.Format

/-- `box_type`. -/
inductive BoxType where
  | hbox | vbox | hvbox | hovbox | box | fits
  deriving BEq, Repr

/-- A break's `(before, width-or-offset, after)` triple. -/
structure BreakSpec where
  before : String
  n : Int
  after : String

/-- `pp_token` (the ones the frontend's printer can produce). -/
inductive Token where
  | text (s : String)
  | brk (fits : BreakSpec) (breaks : BreakSpec)
  | begin (off : Int) (ty : BoxType)
  | «end»
  | newline
  | ifNewline

/-- `pp_queue_elem`: `size` is `Size.t` — negative means unknown (`Size.unknown = -1`; boxes and breaks are enqueued with
`- pp_right_total` and completed by `set_size`). -/
structure QElem where
  size : Int
  token : Token
  length : Nat

instance : Inhabited QElem := ⟨{ size := 0, token := .text "", length := 0 }⟩

/-- `pp_scan_elem`: the queue element is referred to by its index in the queue array; `none` is the dummy element of
`initialize_scan_stack`. -/
structure ScanElem where
  leftTotal : Int
  idx : Option Nat

/-- `pp_format_elem`. -/
structure FormatElem where
  boxType : BoxType
  width : Int

/-- `pp_infinity`. -/
def ppInfinity : Int := 1000000010

/-- The formatter (the fields of `Format.formatter` that the output depends on) with its output buffer. -/
structure State where
  scanStack : List ScanElem := []
  formatStack : List FormatElem := []
  margin : Int := 78
  minSpaceLeft : Int := 10
  maxIndent : Int := 68
  spaceLeft : Int := 78
  currentIndent : Int := 0
  isNewLine : Bool := true
  leftTotal : Int := 1
  rightTotal : Int := 1
  currDepth : Nat := 1
  maxBoxes : Nat := 4611686018427387903
  ellipsis : String := "."
  /-- The queue: `queue[head..]` are the pending elements (`Queue.take` advances `head`). -/
  queue : Array QElem := #[]
  head : Nat := 0
  out : String := ""

abbrev FormatM := StateM State

/-- `String.length` (bytes). -/
@[inline] def blen (s : String) : Nat := s.utf8ByteSize

/-- `pp_make_formatter` / `formatter_of_buffer`: the initial state (a dummy system box in the queue, on the scan stack). -/
def initial : State :=
  let sysTok : QElem := { size := -1, token := .begin 0 .hovbox, length := 0 }
  { queue := #[sysTok], head := 0,
    scanStack := [{ leftTotal := 1, idx := some 0 }, { leftTotal := -1, idx := none }] }

/-! ### Output functions (`formatter_of_buffer`: `display_newline`, `display_blanks`). -/

def outString (s : String) : FormatM Unit := modify fun st => { st with out := st.out ++ s }
def outNewline : FormatM Unit := outString "\n"
def outSpaces (n : Int) : FormatM Unit := if n > 0 then outString (String.ofList (List.replicate n.toNat ' ')) else pure ()
def outIndent (n : Int) : FormatM Unit := outSpaces n

/-! ### The main pretty-printing functions. -/

/-- `format_pp_text`. -/
def formatPpText (size : Int) (text : String) : FormatM Unit := do
  modify fun st => { st with spaceLeft := st.spaceLeft - size }
  outString text
  modify fun st => { st with isNewLine := false }

/-- `format_string`. -/
def formatString (s : String) : FormatM Unit :=
  if s ≠ "" then formatPpText (blen s) s else pure ()

/-- `break_new_line`. -/
def breakNewLine (b : BreakSpec) (width : Int) : FormatM Unit := do
  formatString b.before
  outNewline
  modify fun st => { st with isNewLine := true }
  let st ← get
  let indent := st.margin - width + b.n
  let realIndent := min st.maxIndent indent
  set { st with currentIndent := realIndent, spaceLeft := st.margin - realIndent }
  outIndent realIndent
  formatString b.after

/-- `break_line`. -/
def breakLine (width : Int) : FormatM Unit := breakNewLine { before := "", n := 0, after := "" } width

/-- `break_same_line`. -/
def breakSameLine (b : BreakSpec) : FormatM Unit := do
  formatString b.before
  modify fun st => { st with spaceLeft := st.spaceLeft - b.n }
  outSpaces b.n
  formatString b.after

/-- `pp_force_break_line`. -/
def ppForceBreakLine : FormatM Unit := do
  let st ← get
  match st.formatStack with
  | [] => outNewline
  | fe :: _ =>
    if fe.width > st.spaceLeft then
      match fe.boxType with
      | .fits | .hbox => pure ()
      | _ => breakLine fe.width

/-- `Queue.take_opt`. -/
def queueTakeOpt : FormatM (Option QElem) := do
  let st ← get
  if h : st.head < st.queue.size then
    set { st with head := st.head + 1 }
    return some st.queue[st.head]
  else return none

/-- `Queue.peek_opt`. -/
def queuePeekOpt : FormatM (Option QElem) := do
  let st ← get
  if h : st.head < st.queue.size then return some st.queue[st.head] else return none

/-- `pp_skip_token`. -/
def ppSkipToken : FormatM Unit := do
  match ← queueTakeOpt with
  | none => pure ()
  | some e => modify fun st => { st with leftTotal := st.leftTotal - e.length, spaceLeft := st.spaceLeft + e.size }

/-- `format_pp_token`. -/
def formatPpToken (size : Int) : Token → FormatM Unit
  | .text s => formatPpText size s
  | .begin off ty => do
    let st ← get
    let insertionPoint := st.margin - st.spaceLeft
    if insertionPoint > st.maxIndent then ppForceBreakLine
    let st ← get
    let width := st.spaceLeft - off
    let boxType := match ty with
      | .vbox => BoxType.vbox
      | _ => if size > st.spaceLeft then ty else .fits
    set { st with formatStack := { boxType, width } :: st.formatStack }
  | .«end» => modify fun st => { st with formatStack := st.formatStack.drop 1 }
  | .newline => do
    let st ← get
    match st.formatStack with
    | [] => outNewline
    | fe :: _ => breakLine fe.width
  | .ifNewline => do
    let st ← get
    if st.currentIndent != st.margin - st.spaceLeft then ppSkipToken
  | .brk fits breaks => do
    let st ← get
    match st.formatStack with
    | [] => pure ()
    | fe :: _ =>
      match fe.boxType with
      | .hovbox =>
        if size + blen breaks.before > st.spaceLeft then breakNewLine breaks fe.width else breakSameLine fits
      | .box =>
        if st.isNewLine then breakSameLine fits
        else if size + blen breaks.before > st.spaceLeft then breakNewLine breaks fe.width
        else if st.currentIndent > st.margin - fe.width + breaks.n then breakNewLine breaks fe.width
        else breakSameLine fits
      | .hvbox => breakNewLine breaks fe.width
      | .fits => breakSameLine fits
      | .vbox => breakNewLine breaks fe.width
      | .hbox => breakSameLine fits

/-- `advance_left`. -/
partial def advanceLeft : FormatM Unit := do
  match ← queuePeekOpt with
  | none => pure ()
  | some e =>
    let st ← get
    let pendingCount := st.rightTotal - st.leftTotal
    if e.size ≥ 0 || pendingCount ≥ st.spaceLeft then
      let _ ← queueTakeOpt
      let size := if e.size ≥ 0 then e.size else ppInfinity
      formatPpToken size e.token
      modify fun st => { st with leftTotal := e.length + st.leftTotal }
      advanceLeft

/-- `pp_enqueue`: returns the index of the enqueued element. -/
def ppEnqueue (tok : QElem) : FormatM Nat := do
  let st ← get
  let idx := st.queue.size
  set { st with rightTotal := st.rightTotal + tok.length, queue := st.queue.push tok }
  return idx

/-- `enqueue_advance`. -/
def enqueueAdvance (tok : QElem) : FormatM Unit := do let _ ← ppEnqueue tok; advanceLeft

/-- `enqueue_string_as`. -/
def enqueueStringAs (size : Nat) (s : String) : FormatM Unit :=
  enqueueAdvance { size := size, token := .text s, length := size }

/-- `initialize_scan_stack`. -/
def initializeScanStack : FormatM Unit :=
  modify fun st => { st with scanStack := [{ leftTotal := -1, idx := none }] }

/-- `set_size`. -/
def setSize (ty : Bool) : FormatM Unit := do
  let st ← get
  match st.scanStack with
  | [] => pure ()
  | se :: rest =>
    match se.idx with
    | none =>
      -- the dummy element: its left_total (-1) is always below pp_left_total (≥ 1)
      if se.leftTotal < st.leftTotal then initializeScanStack
    | some i =>
      let qe : QElem := st.queue[i]!
      let size := qe.size
      if se.leftTotal < st.leftTotal then initializeScanStack
      else
        match qe.token with
        | .brk _ _ =>
          if ty then
            set { st with queue := st.queue.set! i { qe with size := st.rightTotal + size }, scanStack := rest }
        | .begin _ _ =>
          if !ty then
            set { st with queue := st.queue.set! i { qe with size := st.rightTotal + size }, scanStack := rest }
        | _ => pure ()

/-- `scan_push`. -/
def scanPush (b : Bool) (tok : QElem) : FormatM Unit := do
  let idx ← ppEnqueue tok
  if b then setSize true
  modify fun st => { st with scanStack := { leftTotal := st.rightTotal, idx := some idx } :: st.scanStack }

/-- `pp_open_box_gen`. -/
def ppOpenBoxGen (indent : Int) (ty : BoxType) : FormatM Unit := do
  modify fun st => { st with currDepth := st.currDepth + 1 }
  let st ← get
  if st.currDepth < st.maxBoxes then
    scanPush false { size := - st.rightTotal, token := .begin indent ty, length := 0 }
  else if st.currDepth = st.maxBoxes then
    enqueueStringAs (blen st.ellipsis) st.ellipsis

/-- `pp_open_sys_box`. -/
def ppOpenSysBox : FormatM Unit := ppOpenBoxGen 0 .hovbox

/-- `pp_close_box`. -/
def ppCloseBox : FormatM Unit := do
  let st ← get
  if st.currDepth > 1 then
    if st.currDepth < st.maxBoxes then
      let _ ← ppEnqueue { size := 0, token := .«end», length := 0 }
      setSize true
      setSize false
    modify fun st => { st with currDepth := st.currDepth - 1 }

/-- `pp_clear_queue`. -/
def ppClearQueue : FormatM Unit :=
  modify fun st => { st with leftTotal := 1, rightTotal := 1, queue := #[], head := 0 }

/-- `pp_rinit`. -/
def ppRinit : FormatM Unit := do
  ppClearQueue
  initializeScanStack
  modify fun st => { st with formatStack := [], currentIndent := 0, currDepth := 0, spaceLeft := st.margin }
  ppOpenSysBox

/-- `pp_flush_queue`. -/
def ppFlushQueue (b : Bool) : FormatM Unit := do
  let rec closeAll : Nat → FormatM Unit
    | 0 => pure ()
    | n+1 => do
      let st ← get
      if st.currDepth > 1 then ppCloseBox; closeAll n
  closeAll (← get).currDepth
  modify fun st => { st with rightTotal := ppInfinity }
  advanceLeft
  if b then outNewline
  ppRinit

/-- `pp_print_as_size`. -/
def ppPrintAsSize (size : Nat) (s : String) : FormatM Unit := do
  let st ← get
  if st.currDepth < st.maxBoxes then enqueueStringAs size s

/-- `pp_print_string` — a TEXT token whose size is the byte length. -/
def str (s : String) : FormatM Unit := ppPrintAsSize (blen s) s

/-- `pp_print_newline` (`@.`). -/
def printNewline : FormatM Unit := ppFlushQueue true

/-- `pp_print_flush`. -/
def printFlush : FormatM Unit := ppFlushQueue false

/-- `pp_force_newline` (`@\n`). -/
def forceNewline : FormatM Unit := do
  let st ← get
  if st.currDepth < st.maxBoxes then enqueueAdvance { size := 0, token := .newline, length := 0 }

/-- `pp_print_custom_break`. -/
def ppPrintCustomBreak (fits breaks : BreakSpec) : FormatM Unit := do
  let st ← get
  if st.currDepth < st.maxBoxes then
    let size := - st.rightTotal
    let length := blen fits.before + fits.n.toNat + blen fits.after
    scanPush true { size, token := .brk fits breaks, length }

/-- `pp_print_break width offset` (`@;<width offset>`; `@;` and `@ ` are `brk 1 0`, `@,` is `brk 0 0`). -/
def brk (width offset : Int) : FormatM Unit :=
  ppPrintCustomBreak { before := "", n := width, after := "" } { before := "", n := offset, after := "" }

/-- `@;` / `@ ` -/
def sp : FormatM Unit := brk 1 0

/-- `@[<v n>` -/
def openVbox (n : Int) : FormatM Unit := ppOpenBoxGen n .vbox
/-- `@[<hov n>` -/
def openHovbox (n : Int) : FormatM Unit := ppOpenBoxGen n .hovbox
/-- `@[<hv n>` -/
def openHvbox (n : Int) : FormatM Unit := ppOpenBoxGen n .hvbox
/-- `@[<b n>` / `@[` (`open_box_of_string ""` is `Pp_box` with indent 0) -/
def openBox (n : Int) : FormatM Unit := ppOpenBoxGen n .box
/-- `@[<h>` -/
def openHbox : FormatM Unit := ppOpenBoxGen 0 .hbox
/-- `@]` -/
def closeBox : FormatM Unit := ppCloseBox

/-- `%i`. -/
def int (i : Int) : FormatM Unit := str (toString i)

/-- `Format.fprintf (formatter_of_buffer b) "%a@." pp x` followed by `Buffer.contents b`. -/
def render (pp : FormatM Unit) : String :=
  let (_, st) := (do pp; printNewline : FormatM Unit).run initial
  st.out

/-- `Format.asprintf "%a" pp x`-like rendering WITHOUT the trailing flush newline: `flush_str_formatter` semantics
(`pp_flush_queue false`), used for `integer_constant_to_string`'s `(max_int %a)` strings. -/
def renderFlush (pp : FormatM Unit) : String :=
  let (_, st) := (do pp; printFlush : FormatM Unit).run initial
  st.out

end RefinedCFrontend.OCaml.Format
