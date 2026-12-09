From refinedc.typing Require Import typing.
Definition other (n : Z) : Prop := n - n = 0.
Global Instance simplify_other n : SimplBoth (other n) True.
Proof. intros b; constructor; split; intro H; unfold other; lia. Qed.
