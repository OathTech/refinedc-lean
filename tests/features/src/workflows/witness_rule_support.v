From refinedc.typing Require Import typing.
Global Instance simplify_multiple n : SimplBoth (20 = n * 5) (n = 4).
Proof. split; lia. Qed.
