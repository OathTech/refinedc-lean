From refinedc.typing Require Import typing.
Definition marked (n : Z) : Prop := n + 0 = n.
Global Instance simplify_marked n : SimplBoth (marked n) True.
Proof. intros b; constructor; split; intro H; unfold marked; lia. Qed.
