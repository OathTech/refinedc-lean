From refinedc.typing Require Import typing.
Definition marked (n : Z) : Prop := n + 0 = n.
Lemma mark_any n : marked n. Proof. unfold marked; lia. Qed.
