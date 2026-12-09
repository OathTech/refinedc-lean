(* Two-field specialization of linux/casestudies/proofs/pgtable/pgtable_lemmas.v. *)
From refinedc.typing Require Import typing.
Record Bytes := mk_bytes { low : Z; high : Z }.
Definition bytes_repr b := bf_cons 0 8 (low b) (bf_cons 8 8 (high b) bf_nil).
Arguments bytes_repr _ /.
Definition bytes_wf b := 0 ≤ low b ∧ low b < 256 ∧ 0 ≤ high b ∧ high b < 256.
Global Typeclasses Opaque bytes_wf.
Global Instance simplify_bytes_wf b : SimplImpl (bytes_wf b) (0 ≤ low b ∧ low b < 256 ∧ 0 ≤ high b ∧ high b < 256).
Proof. done. Qed.
Global Instance bytes_desc : BitfieldDesc Bytes := {| bitfield_it := u32; bitfield_repr := bytes_repr; bitfield_wf := bytes_wf |}.
