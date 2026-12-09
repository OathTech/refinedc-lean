import RefinedCFrontend.AilToCoq
/-!
Frontend selection for the experimental integration harness. The default is the
unchanged upstream translator. Extension packages register from their own side;
neither this module nor any upstream executable imports them. Registration is a
startup operation, before translation or concurrent work begins.
-/

set_option autoImplicit false

namespace CaesiumHarness.Frontend
open RefinedCFrontend

abbrev Translator := String → AilToCoq.TypedAil → AilToCoq.M CoqAst.T

structure Extension where
  name : String
  /-- The package-relative policy file and entry identifier, carried with the route. -/
  policy : String
  translate : Translator

def upstream : Extension :=
  { name := "upstream", policy := "frontend/NORMALISATION.md", translate := AilToCoq.translate }

private initialize extensions : IO.Ref (Array Extension) ← IO.mkRef #[]

/-- Duplicate or invalid registrations are implementation errors, never fallback. -/
def register (extension : Extension) : IO Unit := do
  if extension.name.isEmpty || extension.name == upstream.name || extension.policy.isEmpty then
    throw (IO.userError "frontend-registration: expected a nonempty, non-upstream name and policy")
  let entries ← extensions.get
  if entries.any (fun e => e.name == extension.name) then
    throw (IO.userError s!"frontend-registration: duplicate name {extension.name}")
  extensions.set (entries.push extension)

/-- No selection always means upstream, even when extensions are linked.
An explicit unknown selection is a named refusal; registered failures propagate. -/
def resolve (selection : Option String) : IO (Except String Extension) := do
  match selection with
  | none => return .ok upstream
  | some name =>
    match (← extensions.get).find? (fun e => e.name == name) with
    | some extension => return .ok extension
    | none => return .error s!"unsupported-extension: {name}"

end CaesiumHarness.Frontend
