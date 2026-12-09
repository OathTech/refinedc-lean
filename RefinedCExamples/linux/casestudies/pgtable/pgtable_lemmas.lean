import RefinedC.Typing
/-!
The side file the Lean-annotated `linux/casestudies/pgtable.c` imports (`//@rc::import pgtable_lemmas from
RefinedCExamples.linux.casestudies.pgtable`): upstream's `linux/casestudies/proofs/pgtable/pgtable_lemmas.v`
(RefinedC 2e89846b; a file of upstream's `linux/` folder, which upstream distributes under GPL-2.0: this port
carries that licence, SPDX-License-Identifier: GPL-2.0-only) transcribed into Lean by hand
— the records `Pte`, `Attr`, `Prot` (their projections `export`ed,
as Coq's are global names) with their representation functions (`Arguments f _/` as the port's `simpl_arguments f _ /`),
well-formedness predicates (`Typeclasses Opaque` as `hint_opaque`), `BitfieldDesc` instances, `SimplImpl` instances (the
upstream's `ltac:(eval unfold …)` body written out), `SimplExist`/`SimplForall` instances, the `mm_callbacks` record and the
constants; every instance at upstream's cost in the port's convention (`priority := 1001 - c`), the proofs Lean's. Not
carried: upstream's `Settable` instance (coq-record-update's `settable! mk_pte <…>`, which gives `r <| f := v |>`) — Lean's
structure update `{ r with f := v }` is built in, so the copy's holes write that and no instance is needed (an elaboration
device of upstream's dependency, not an item of the port).
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
-- L-namespace: a side file declares in the namespace of its module path, as the printed modules do
namespace RefinedCExamples.linux.casestudies.pgtable.pgtable_lemmas

/-! pte -/

/-- `pgtable_lemmas.v:5`: `Record Pte := mk_pte { … }`. -/
structure Pte where mk_pte ::
  pte_valid : Bool
  pte_type : Int
  pte_leaf_attr_lo : Int
  pte_addr : Int
  pte_undef : Int
  pte_leaf_attr_hi : Int
export Pte (pte_valid pte_type pte_leaf_attr_lo pte_addr pte_undef pte_leaf_attr_hi)

/-- `pgtable_lemmas.v:17`. -/
def empty_pte : Pte := {
  pte_valid := false,
  pte_type := 0,
  pte_leaf_attr_lo := 0,
  pte_addr := 0,
  pte_undef := 0,
  pte_leaf_attr_hi := 0 }

/-- `pgtable_lemmas.v:26`: `empty_pte <| pte_addr := a |>`. -/
def mk_pte_addr (a : addr) : Pte := { empty_pte with pte_addr := a }

/-- `pgtable_lemmas.v:28`. -/
def pte_repr (p : Pte) : Int :=
  bf_cons 0 1 (bool_to_Z p.pte_valid) <|
  bf_cons 1 1 p.pte_type <|
  bf_cons 2 10 p.pte_leaf_attr_lo <|
  bf_cons 12 36 p.pte_addr <|
  bf_cons 48 3 p.pte_undef <|
  bf_cons 51 13 p.pte_leaf_attr_hi <|
  bf_nil
-- `pgtable_lemmas.v:37`: `Arguments pte_repr _/`.
simpl_arguments pte_repr _ /

/-- `pgtable_lemmas.v:39`. -/
def pte_wf (p : Pte) : Prop :=
  0 ≤ bool_to_Z p.pte_valid ∧ bool_to_Z p.pte_valid < Z.pow 2 1 ∧
  0 ≤ p.pte_type ∧ p.pte_type < Z.pow 2 1 ∧
  0 ≤ p.pte_leaf_attr_lo ∧ p.pte_leaf_attr_lo < Z.pow 2 10 ∧
  0 ≤ p.pte_addr ∧ p.pte_addr < Z.pow 2 36 ∧
  0 ≤ p.pte_undef ∧ p.pte_undef < Z.pow 2 3 ∧
  0 ≤ p.pte_leaf_attr_hi ∧ p.pte_leaf_attr_hi < Z.pow 2 13
-- `pgtable_lemmas.v:46`: `Global Typeclasses Opaque pte_wf`.
hint_opaque pte_wf : typeclass_instances

/-- `pgtable_lemmas.v:48`: `SimplImpl (pte_wf p) <pte_wf unfolded>`; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_pte_wf_impl (p : Pte) : SimplImpl (pte_wf p)
    (0 ≤ bool_to_Z p.pte_valid ∧ bool_to_Z p.pte_valid < Z.pow 2 1 ∧
     0 ≤ p.pte_type ∧ p.pte_type < Z.pow 2 1 ∧
     0 ≤ p.pte_leaf_attr_lo ∧ p.pte_leaf_attr_lo < Z.pow 2 10 ∧
     0 ≤ p.pte_addr ∧ p.pte_addr < Z.pow 2 36 ∧
     0 ≤ p.pte_undef ∧ p.pte_undef < Z.pow 2 3 ∧
     0 ≤ p.pte_leaf_attr_hi ∧ p.pte_leaf_attr_hi < Z.pow 2 13) :=
  ⟨Iff.rfl⟩

/-- `pgtable_lemmas.v:52`. -/
@[li_instance] instance (priority := 1001 - 0) Pte_BitfieldDesc : BitfieldDesc Pte := {
  bitfield_it := u64,
  bitfield_repr := pte_repr,
  bitfield_wf := pte_wf }

section simpl
variable {GF : BundledGFunctors}
/-- `pgtable_lemmas.v:58`. -/
@[li_instance] instance (priority := 1001 - 0) simpl_exist_Pte : SimplExist (GF := GF) Pte
    (fun P => iprop(∃ valid type leaf_attr_lo addr undef leaf_attr_hi,
      P { pte_valid := valid, pte_type := type, pte_leaf_attr_lo := leaf_attr_lo, pte_addr := addr,
          pte_undef := undef, pte_leaf_attr_hi := leaf_attr_hi })) where
  simpl_exist P := by
    iintro ⟨%valid, %type, %leaf_attr_lo, %addr, %undef, %leaf_attr_hi, H⟩
    iexists _; iexact H
/-- `pgtable_lemmas.v:69`. -/
@[li_instance] instance (priority := 1001 - 0) simpl_forall_Pte (P : Pte → Prop) : SimplForall Pte 6 P
    (∀ valid type leaf_attr_lo addr undef leaf_attr_hi,
      P { pte_valid := valid, pte_type := type, pte_leaf_attr_lo := leaf_attr_lo, pte_addr := addr,
          pte_undef := undef, pte_leaf_attr_hi := leaf_attr_hi }) where
  simpl_forall_proof h := fun ⟨valid, type, leaf_attr_lo, addr, undef, leaf_attr_hi⟩ =>
    h valid type leaf_attr_lo addr undef leaf_attr_hi
end simpl

/-- `pgtable_lemmas.v:81`. -/
def addr_of (n : Int) : Int := bf_slice 12 36 n

/-! pte attr -/

/-- `pgtable_lemmas.v:86`. -/
structure Attr where
  attr_lo_s1_attridx : Int
  attr_lo_s1_ap : Int
  attr_lo_s1_sh : Int
  attr_lo_s1_af : Bool
  attr_hi_s1_xn : Bool
export Attr (attr_lo_s1_attridx attr_lo_s1_ap attr_lo_s1_sh attr_lo_s1_af attr_hi_s1_xn)

/-- `pgtable_lemmas.v:94`. -/
def attr_repr (a : Attr) : Int :=
  bf_cons 2 2 a.attr_lo_s1_attridx <|
  bf_cons 6 2 a.attr_lo_s1_ap <|
  bf_cons 8 2 a.attr_lo_s1_sh <|
  bf_cons 10 1 (bool_to_Z a.attr_lo_s1_af) <|
  bf_cons 54 1 (bool_to_Z a.attr_hi_s1_xn)
  bf_nil
-- `pgtable_lemmas.v:102`: `Arguments attr_repr _/`.
simpl_arguments attr_repr _ /

/-- `pgtable_lemmas.v:104`. -/
def attr_wf (a : Attr) : Prop :=
  0 ≤ a.attr_lo_s1_attridx ∧ a.attr_lo_s1_attridx < Z.pow 2 2 ∧
  0 ≤ a.attr_lo_s1_ap ∧ a.attr_lo_s1_ap < Z.pow 2 2 ∧
  0 ≤ a.attr_lo_s1_sh ∧ a.attr_lo_s1_sh < Z.pow 2 2 ∧
  0 ≤ bool_to_Z a.attr_lo_s1_af ∧ bool_to_Z a.attr_lo_s1_af < Z.pow 2 1 ∧
  0 ≤ bool_to_Z a.attr_hi_s1_xn ∧ bool_to_Z a.attr_hi_s1_xn < Z.pow 2 1
-- `pgtable_lemmas.v:110`: `Global Typeclasses Opaque attr_wf`.
hint_opaque attr_wf : typeclass_instances

/-- `pgtable_lemmas.v:112`; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_attr_wf_impl (a : Attr) : SimplImpl (attr_wf a)
    (0 ≤ a.attr_lo_s1_attridx ∧ a.attr_lo_s1_attridx < Z.pow 2 2 ∧
     0 ≤ a.attr_lo_s1_ap ∧ a.attr_lo_s1_ap < Z.pow 2 2 ∧
     0 ≤ a.attr_lo_s1_sh ∧ a.attr_lo_s1_sh < Z.pow 2 2 ∧
     0 ≤ bool_to_Z a.attr_lo_s1_af ∧ bool_to_Z a.attr_lo_s1_af < Z.pow 2 1 ∧
     0 ≤ bool_to_Z a.attr_hi_s1_xn ∧ bool_to_Z a.attr_hi_s1_xn < Z.pow 2 1) :=
  ⟨Iff.rfl⟩

/-- `pgtable_lemmas.v:116`. -/
@[li_instance] instance (priority := 1001 - 0) Attr_BitfieldDesc : BitfieldDesc Attr := {
  bitfield_it := u64,
  bitfield_repr := attr_repr,
  bitfield_wf := attr_wf }

/-! pte prot -/

/-- `pgtable_lemmas.v:124`. -/
structure Prot where
  prot_x : Bool
  prot_w : Bool
  prot_r : Bool
  prot_device : Bool
export Prot (prot_x prot_w prot_r prot_device)

/-- `pgtable_lemmas.v:131`. -/
def prot_repr (p : Prot) : Int :=
  bf_cons 0 1 (bool_to_Z p.prot_x) <|
  bf_cons 1 1 (bool_to_Z p.prot_w) <|
  bf_cons 2 1 (bool_to_Z p.prot_r) <|
  bf_cons 3 1 (bool_to_Z p.prot_device) <|
  bf_nil
-- `pgtable_lemmas.v:138`: `Arguments prot_repr _/`.
simpl_arguments prot_repr _ /

/-- `pgtable_lemmas.v:140`. -/
def prot_wf (p : Prot) : Prop :=
  0 ≤ bool_to_Z p.prot_x ∧ bool_to_Z p.prot_x < Z.pow 2 1 ∧
  0 ≤ bool_to_Z p.prot_w ∧ bool_to_Z p.prot_w < Z.pow 2 1 ∧
  0 ≤ bool_to_Z p.prot_r ∧ bool_to_Z p.prot_r < Z.pow 2 1 ∧
  0 ≤ bool_to_Z p.prot_device ∧ bool_to_Z p.prot_device < Z.pow 2 1
-- `pgtable_lemmas.v:145`: `Global Typeclasses Opaque prot_wf`.
hint_opaque prot_wf : typeclass_instances

/-- `pgtable_lemmas.v:147`; cost 0. -/
@[li_instance] instance (priority := 1001 - 0) simpl_prot_wf_impl (p : Prot) : SimplImpl (prot_wf p)
    (0 ≤ bool_to_Z p.prot_x ∧ bool_to_Z p.prot_x < Z.pow 2 1 ∧
     0 ≤ bool_to_Z p.prot_w ∧ bool_to_Z p.prot_w < Z.pow 2 1 ∧
     0 ≤ bool_to_Z p.prot_r ∧ bool_to_Z p.prot_r < Z.pow 2 1 ∧
     0 ≤ bool_to_Z p.prot_device ∧ bool_to_Z p.prot_device < Z.pow 2 1) :=
  ⟨Iff.rfl⟩

/-- `pgtable_lemmas.v:151`. -/
@[li_instance] instance (priority := 1001 - 0) Prot_BitfieldDesc : BitfieldDesc Prot := {
  bitfield_it := u64,
  bitfield_repr := prot_repr,
  bitfield_wf := prot_wf }

section simpl
variable {GF : BundledGFunctors}
/-- `pgtable_lemmas.v:156`. -/
@[li_instance] instance (priority := 1001 - 0) simpl_exist_Prot : SimplExist (GF := GF) Prot
    (fun P => iprop(∃ x w r device, P { prot_x := x, prot_w := w, prot_r := r, prot_device := device })) where
  simpl_exist P := by
    iintro ⟨%x, %w, %r, %device, H⟩
    iexists _; iexact H
/-- `pgtable_lemmas.v:159`. -/
@[li_instance] instance (priority := 1001 - 0) simpl_forall_Prot (P : Prot → Prop) : SimplForall Prot 4 P
    (∀ x w r device, P { prot_x := x, prot_w := w, prot_r := r, prot_device := device }) where
  simpl_forall_proof h := fun ⟨x, w, r, device⟩ => h x w r device
end simpl

/-! struct, const -/

/-- `pgtable_lemmas.v:165`. -/
structure mm_callbacks where
  virt_to_phys : Int → Int
export mm_callbacks (virt_to_phys)

/-- `pgtable_lemmas.v:169–178`. -/
def max_level : Int := 4
def mtype_device : Int := 5
def mtype_normal : Int := 0
def pte_type_block : Int := 0
def pte_type_page : Int := 1
def pte_type_table : Int := 1
def ap_rw : Int := 1
def ap_ro : Int := 3
def sh_is : Int := 3
def err_code : Int := 22
end RefinedCExamples.linux.casestudies.pgtable.pgtable_lemmas
