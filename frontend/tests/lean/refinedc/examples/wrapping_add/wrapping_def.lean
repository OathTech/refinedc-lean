/-
refinedc/examples/wrapping_add/wrapping_def.lean — the side file `examples/wrapping_add.c` imports for code
(`//@rc::import wrapping_def from refinedc.examples.wrapping_add (for code only)`): the transcription of RefinedC's
`examples/proofs/wrapping_add/wrapping_def.v` (upstream at 2e89846b, BSD), a fixture of the Lean printer's test
package, like for like over the port's notation. `Global Typeclasses Opaque WrappingAdd` is the port's
`hint_opaque WrappingAdd : typeclass_instances` (the hint database's unification unfolds unregistered constants, as
Coq's resolution unfolds everything not `Typeclasses Opaque`; the ledger's L-opaque).
-/
import RefinedC.Caesium.notation
import RefinedC.Lithium.pure_definitions  -- `hint_opaque` and its database `typeclass_instances`
open RefinedC.Caesium
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace refinedc.examples.wrapping_add.wrapping_def

def WrappingAdd (it1 it2 : int_type) (es : List expr) : expr :=
  match es with
  | [e1, e2] => e1 +{IntOp it1, IntOp it2} e2
  | _ => Val VOID

@[li_instance] instance WrappingAdd_wf (it1 it2 : int_type) : MacroWfSubst (WrappingAdd it1 it2) where
  macro_wf_subst x v es := by
    match es with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ => simp [WrappingAdd, subst]

-- `Global Typeclasses Opaque WrappingAdd.` (wrapping_def.v's last line)
hint_opaque WrappingAdd : typeclass_instances

end refinedc.examples.wrapping_add.wrapping_def
