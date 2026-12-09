/-!
# RefinedCFrontend.CoqPath — `frontend/coq_path.ml` (RefinedC 2e89846b), the part the generated files depend on

The Coq logical path of a generated file (`From refinedc.examples.binary_search Require Import generated_code.`) is the
project's `coq_root` appended with the source's directory members and base name (`main.ml` `run`), each member checked
by `member_of_string`.
-/

namespace RefinedCFrontend.CoqPath

abbrev Member := String

/-- `member_of_string`: letters, digits and underscores, starting with a letter; otherwise `Invalid_argument`. -/
def memberOfString (s : String) : Except String Member := do
  let invalid (r : String) : Except String Member :=
    .error s!"Name \"{s}\" is invalid as a Coq path member: it {r}."
  if s.length = 0 then invalid "is empty"
  else
    for c in s.toList do
      if c.isAlpha || c.isDigit || c == '_' then pure ()
      else if (' ' ≤ c && c ≤ '~') then
        return ← invalid s!"contains '{c}'"
      else
        return ← invalid "uses non-printable ASCII characters"
    match s.toList with
    | c :: _ => if c.isAlpha then pure s else invalid s!"starts with '{c}'"
    | [] => invalid "is empty"

/-- `path = Path of member * member list`. -/
structure Path where
  head : Member
  rest : List Member
  deriving Repr, Inhabited

/-- `path_of_string`. -/
def pathOfString (s : String) : Except String Path :=
  let members := s.splitOn "."
  match members.mapM memberOfString with
  | .error msg => .error s!"String \"{s}\" is not a valid Coq module path.\n{msg}"
  | .ok (m :: ms) => pure { head := m, rest := ms }
  | .ok [] => .error s!"String \"{s}\" is not a valid Coq module path.\nThe empty module path is forbidden."

/-- `append`. -/
def append (p : Path) (suff : List Member) : Path := { p with rest := p.rest ++ suff }

/-- `to_string`. -/
def toString (p : Path) : String := ".".intercalate (p.head :: p.rest)

end RefinedCFrontend.CoqPath
