From refinedc.typing Require Import typing.
From feature_suite.src.extensions.manual Require Import generated_code generated_spec.
Section proof.
Context `{!typeG Σ}.
Lemma feature_manual_body : ⊢ typed_function impl_manual type_of_manual.
Proof.
  start_function "manual" ([]).
  split_blocks (∅ : gmap label (iProp Σ)) (@nil Prop).
  repeat liRStep.
Qed.
End proof.
