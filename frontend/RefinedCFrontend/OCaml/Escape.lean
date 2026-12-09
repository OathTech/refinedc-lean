/-!
# RefinedCFrontend.OCaml.Escape — OCaml's `%S` (`String.escaped` in double quotes) and `%i`

`coq_pp.ml` prints Coq string literals with `%S`: `"\"" ^ String.escaped s ^ "\""` (CamlinternalFormat
`string_to_caml_string`), where `String.escaped` (`Bytes.escaped`, 4.14.2) maps `"` and `\` to a backslash pair, `\n`
`\t` `\r` `\b` to their two-character escapes, every other printable ASCII byte (`' '`..`'~'`) to itself and every other
BYTE to `\ddd` (three decimal digits) — byte-wise, so a UTF-8 identifier is escaped byte by byte.
-/

namespace RefinedCFrontend.OCaml

/-- `String.escaped`, byte-wise. -/
def stringEscaped (s : String) : String := Id.run do
  let mut out := ""
  for b in s.toUTF8 do
    let c := b.toNat
    if c = 34 then out := out ++ "\\\""
    else if c = 92 then out := out ++ "\\\\"
    else if c = 10 then out := out ++ "\\n"
    else if c = 9 then out := out ++ "\\t"
    else if c = 13 then out := out ++ "\\r"
    else if c = 8 then out := out ++ "\\b"
    else if 32 ≤ c ∧ c ≤ 126 then out := out.push (Char.ofNat c)
    else
      let d := toString c
      out := out ++ "\\" ++ (String.ofList (List.replicate (3 - d.length) '0')) ++ d
  return out

/-- `%S`. -/
def camlString (s : String) : String := "\"" ++ stringEscaped s ++ "\""

/-- `%i` / `%d` / `string_of_int`. -/
def camlInt (i : Int) : String := toString i

/-- `Printexc.to_string` of `Assert_failure (file, line, col)` (`assert`'s 0-based column; the range it prints is
the six bytes of the keyword): the text RefinedC's Cmdliner shows for an uncaught `assert false`. -/
def assertFailure (file : String) (line col : Nat) : String :=
  s!"File \"{file}\", line {line}, characters {col}-{col + 6}: Assertion failed"

end RefinedCFrontend.OCaml
