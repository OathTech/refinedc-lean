import RefinedC.Caesium.notation
import RefinedC.Caesium.LeanSupport.LithiumInstances
/-!
The side file the Lean-annotated `examples/wrapping_add.c` imports for code (`//@rc::import wrapping_def from
RefinedCExamples.examples.wrapping_add (for code only)`): upstream's `examples/proofs/wrapping_add/wrapping_def.v`
(RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) in Lean, the same transcription as the printer's test
fixture `frontend/tests/lean/refinedc/examples/wrapping_add/wrapping_def.lean` — the macro `WrappingAdd` over the
port's notation and its `MacroWfSubst` instance (a consumer's instance of a port class, found by Lean's instance
search as upstream's `Global Program Instance` is by Coq's); upstream's `Global Typeclasses Opaque WrappingAdd`
(`wrapping_def.v:13`) is the port's `hint_opaque` registration at the head of `wrapping_rules.lean`: the command is the
Lithium port's, which this code-only file does not import, and the registration is observed only where the typing
rule is (instance search in the proof modules, which import both).
-/
open RefinedC.Caesium
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.examples.wrapping_add.wrapping_def

def WrappingAdd (it1 it2 : int_type) (es : List expr) : expr :=
  match es with
  | [e1, e2] => e1 +{IntOp it1, IntOp it2} e2
  | _ => Val VOID

@[li_instance] instance (priority := 1001 - 0) WrappingAdd_wf (it1 it2 : int_type) : MacroWfSubst (WrappingAdd it1 it2) where
  macro_wf_subst x v es := by
    match es with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ => simp [WrappingAdd, subst]
end RefinedCExamples.examples.wrapping_add.wrapping_def
