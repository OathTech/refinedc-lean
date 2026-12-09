From refinedc.typing Require Import typing.
From feature_suite.src.extensions.manual_namespaced Require Import generated_code generated_spec.
Section proof.
Context `{!typeG Σ}.
Lemma feature_manual_body : ⊢ typed_function impl_manual_namespaced type_of_manual_namespaced.
Proof.
  start_function "manual_namespaced" ([]).
  split_blocks (∅ : gmap label (iProp Σ)) (@nil Prop).
  repeat liRStep.
Qed.
End proof.
