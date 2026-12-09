import Implementation
import CerberusImpl
import IntegerImpl
import Ctype
import IntegerType
import Symbol
/-!
# RefinedCFrontend.HafniumImpl — the implementation `ail_to_coq.ml` computes layouts with

RefinedC's frontend runs Cerberus under `Ocaml_implementation.HafniumImpl` (`cerb_wrapper.ml:44`), and
`ail_to_coq.ml` reads `HafniumImpl.impl.{sizeof_ity, alignof_ity, typeof_enum, sizeof_pointer, alignof_pointer,
sizeof_fty, alignof_fty}` and `hafniumIntImpl` (for `interpret_genTypeCategory` and `impl_signed Char`).
`HafniumImpl` (`ocaml_implementation.ml:357-396`) is `DefaultImpl` with `is_signed_ity = Common.is_signed_ity
~typeof_enum:DefaultImpl.typeof_enum ~char_is_signed:false` and `precision_ity` derived from it: the size and
alignment tables are DefaultImpl's, which cerberus-lean's `CerberusImpl`/`Implementation` transcribe (the enum
registry is the sigma's `enum_definitions`, passed as the reader). Since the Cerberus D20 pin the port's desugaring and
typing (`Pipeline.lean`) run under the same `profile` below, so plain `char` is unsigned on both sides.
-/

namespace RefinedCFrontend.HafniumImpl

abbrev EnumDefs := Fmap sym integerType

/-- The Cerberus implementation profile (contract D20) under which every frontend call of this port runs: desugaring
and typing (`Pipeline.lean`) and type interpretation (`AilToCoq.lean`). Select it here only. -/
@[instance_reducible] def profile : CerberusImpl.ImplProfile := CerberusImpl.hafniumImpl

/-- `hafniumIntImpl.impl_signed Char` = `char_is_signed:false`, read from the same profile. -/
def implSignedChar : Bool := @CerberusImpl.ImplProfile.char_is_signed profile

/-- `DefaultImpl.typeof_enum` over the sigma's registry; `none` where the OCaml `failwith`s "… was not registered". -/
def typeofEnum (enumDefs : EnumDefs) (tag : sym) : Option integerType :=
  ((fmapElements enumDefs).find? (fun (k, _) => k == tag)).map (·.2)

/-- `Common.is_signed_ity ~typeof_enum ~char_is_signed:false` (`ocaml_implementation.ml:79-94`): an enum is
resolved first; `Char` answers `char_is_signed`. `none` where `typeof_enum` fails. -/
def isSignedIty (enumDefs : EnumDefs) (ity : integerType) : Option Bool :=
  let ity' := match ity with
    | .Enum0 tag => typeofEnum enumDefs tag
    | _ => some ity
  ity'.map fun ity' => match ity' with
    | .Char0 => implSignedChar
    | _ => (letI : CerberusImpl.ImplProfile := profile; CerberusImpl.is_signed_ity ity')

/-- `DefaultImpl.sizeof_ity` (normalise, then the table): `Implementation.sizeof_ity` with the enum reader. -/
def sizeofIty (enumDefs : EnumDefs) (ity : integerType) : Option Nat :=
  match ity with
  | .Enum0 tag => (typeofEnum enumDefs tag).bind (fun i => sizeof_ity enumDefs fmapEmpty i)
  | _ => sizeof_ity enumDefs fmapEmpty ity

/-- `DefaultImpl.alignof_ity` = the same table. -/
def alignofIty (enumDefs : EnumDefs) (ity : integerType) : Option Nat := sizeofIty enumDefs ity

/-- `Common.precision_ity ~sizeof_ity ~is_signed_ity`. -/
def precisionIty (enumDefs : EnumDefs) (ity : integerType) : Option Nat :=
  match sizeofIty enumDefs ity, isSignedIty enumDefs ity with
  | some n, some s => some (if s then 8 * n - 1 else 8 * n)
  | _, _ => none

/-- `DefaultImpl.sizeof_pointer` / `alignof_pointer`. -/
def sizeofPointer : Option Nat := some 8
def alignofPointer : Option Nat := some 8

/-- `DefaultImpl.sizeof_fty` / `alignof_fty`: 8 for every real floating type (upstream's own `TODO:hack`). -/
def sizeofFty : floatingType → Option Nat
  | .RealFloating _ => some 8
def alignofFty : floatingType → Option Nat
  | .RealFloating _ => some 8

/-- `hafniumIntImpl : IntegerImpl.implementation` (`ocaml_implementation.ml:399-408`). The `assert false` of the
precision function is the `failwithI` of the port's own `integerImpl`; it is unreachable for the types the
interpretation asks about (every type `sizeof_ity` answers). -/
def intImpl (enumDefs : EnumDefs) : implementation :=
  make_implementation .Two'sComplement
    (fun ity => match isSignedIty enumDefs ity with
      | some b => b
      | none => failwithI "Ocaml_implementation.typeof_enum: was not registered (hafniumIntImpl.impl_signed)")
    (fun ity => match precisionIty enumDefs ity with
      | some n => n
      | none => failwithI "assert false: hafniumIntImpl precision_ity None")
    .Size_t .Ptrdiff_t .Ptraddr_t

end RefinedCFrontend.HafniumImpl
