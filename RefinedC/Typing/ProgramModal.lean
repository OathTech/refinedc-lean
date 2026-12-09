import RefinedC.Typing.ProgramJudgements
/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v:459–601 (BSD).
Strong read/write mask changes, wand/fancy-update laws and IsExcept0 instances.
The masks, delayed resources and reconstruction continuations are unchanged.
Coq proof-mode registrations are deferred; the logical laws are explicit.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]

theorem typed_read_end_mono_strong (a : Bool) (E1 E2 : CoPset) (l : loc) (β : OwnState) (ty : RefinedType GF)
    (ot : op_type) (mc : Bool) (T : val → RefinedType GF → RefinedType GF → IProp GF)
    (ha : (if a then ∅ else E2) = (if a then ∅ else E1)) :
    iprop(ty.ty_own β l ={E1,E2}=∗ ∃ (β' : OwnState) (ty' : RefinedType GF) (P : IProp GF),
      ty'.ty_own β' l ∗ ▷ P ∗ typed_read_end a E2 l β' ty' ot mc (fun v ty2 ty3 =>
        iprop(P -∗ ty2.ty_own β' l -∗ ty3.ty_own_val v ={E2,E1}=∗ ∃ ty2' ty3',
          ty2'.ty_own β l ∗ ty3'.ty_own_val v ∗ T v ty2' ty3'))) ⊢
      typed_read_end a E1 l β ty ot mc T := by
  unfold typed_read_end
  iintro HT Hl
  imod HT $$ Hl with ⟨%β',%ty',%P,Hl,HP,HT⟩
  imod HT $$ Hl with ⟨%q,%v,%ty3,%hly,%hv,Hm,Hv,HT⟩
  rw [ha]
  imodintro; iexists q,v,ty3; iframe Hm Hv %hly %hv
  iintro !> %st Hm Hv
  isimp only [ha] at HT
  imod HT $$ %st Hm Hv with ⟨%ty2,%ty3,Hcast,Hl,HT⟩
  imod HT $$ HP Hl Hcast with ⟨%ty2',%ty3',Hl,Hv,HT⟩
  imodintro; iexists ty2',ty3'; iframe

theorem typed_read_end_wand (a : Bool) (E : CoPset) (l : loc) (β : OwnState) (ty : RefinedType GF)
    (ot : op_type) (mc : Bool) (T T' : val → RefinedType GF → RefinedType GF → IProp GF) :
    typed_read_end a E l β ty ot mc T' -∗ iprop(∀ v ty1 ty2,T' v ty1 ty2 -∗ T v ty1 ty2) -∗
      typed_read_end a E l β ty ot mc T := by
  unfold typed_read_end
  iintro HT Hw Hl
  imod HT $$ Hl with ⟨%q,%v,%ty3,%hly,%hv,Hm,Hv,HT⟩
  imodintro; iexists q,v,ty3; iframe Hm Hv %hly %hv
  iintro !> %st Hm Hv
  imod HT $$ %st Hm Hv with ⟨%ty2,%ty3,Hcast,Hl,HT⟩
  imodintro; iexists ty2,ty3; iframe Hcast Hl
  iapply Hw $$ HT

theorem fupd_typed_read_end (a : Bool) (E : CoPset) (l : loc) (β : OwnState) (ty : RefinedType GF)
    (ot : op_type) (mc : Bool) (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    iprop(|={E}=> typed_read_end a E l β ty ot mc T) ⊢ typed_read_end a E l β ty ot mc T := by
  unfold typed_read_end
  iintro HT Hl; imod HT with HT; iapply HT $$ Hl

theorem typed_write_end_mono_strong (a : Bool) (E1 E2 : CoPset) (ot : op_type) (v1 : val)
    (ty1 : RefinedType GF) (l2 : loc) (β2 : OwnState) (ty2 : RefinedType GF) (T : RefinedType GF → IProp GF)
    (ha : (if a then ∅ else E2) = (if a then ∅ else E1)) :
    iprop(ty1.ty_own_val v1 -∗ ty2.ty_own β2 l2 ={E1,E2}=∗
      ∃ (ty1' : RefinedType GF) (β2' : OwnState) (ty2' : RefinedType GF) (P : IProp GF),
        ty1'.ty_own_val v1 ∗ ty2'.ty_own β2' l2 ∗ ▷ P ∗
        typed_write_end a E2 ot v1 ty1' l2 β2' ty2' (fun ty3 =>
          iprop(P -∗ ty3.ty_own β2' l2 ={E2,E1}=∗ ∃ ty3',ty3'.ty_own β2 l2 ∗ T ty3'))) ⊢
      typed_write_end a E1 ot v1 ty1 l2 β2 ty2 T := by
  unfold typed_write_end
  iintro HT Hl Hv
  imod HT $$ Hv Hl with ⟨%ty1',%β2',%ty2',%P,Hv,Hl,HP,HT⟩
  imod HT $$ Hl Hv with ⟨%hv,Hm,HT⟩
  rw [ha]
  imodintro; iframe Hm %hv
  iintro !> Hl
  isimp only [ha] at HT
  imod HT $$ Hl with ⟨%ty3,Hl,HT⟩
  imod HT $$ HP Hl with ⟨%ty3',Hl,HT⟩
  imodintro; iexists ty3'; iframe

theorem typed_write_end_wand (a : Bool) (E : CoPset) (v1 : val) (ty1 : RefinedType GF) (l2 : loc)
    (β2 : OwnState) (ty2 : RefinedType GF) (ot : op_type) (T T' : RefinedType GF → IProp GF) :
    typed_write_end a E ot v1 ty1 l2 β2 ty2 T' -∗ iprop(∀ ty3,T' ty3 -∗ T ty3) -∗
      typed_write_end a E ot v1 ty1 l2 β2 ty2 T := by
  unfold typed_write_end
  iintro HT Hw Hl Hv
  imod HT $$ Hl Hv with ⟨%hv,Hm,HT⟩
  imodintro; iframe Hm %hv
  iintro !> Hl
  imod HT $$ Hl with ⟨%ty3,Hl,HT⟩
  imodintro; iexists ty3; iframe Hl; iapply Hw $$ HT

theorem fupd_typed_write_end (a : Bool) (E : CoPset) (v1 : val) (ty1 : RefinedType GF) (l2 : loc)
    (β2 : OwnState) (ty2 : RefinedType GF) (ot : op_type) (T : RefinedType GF → IProp GF) :
    iprop(|={E}=> typed_write_end a E ot v1 ty1 l2 β2 ty2 T) ⊢ typed_write_end a E ot v1 ty1 l2 β2 ty2 T := by
  unfold typed_write_end
  iintro HT Hl Hv; imod HT with HT; iapply HT $$ Hl Hv
end RefinedC.Typing

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
@[li_instance] instance (priority := 1001 - 0) is_except_0_typed_read_end (a : Bool) (E : CoPset) (l : loc) (β : OwnState) (ty : RefinedType GF)
    (ot : op_type) (mc : Bool) (T : val → RefinedType GF → RefinedType GF → IProp GF) :
    IsExcept0 (typed_read_end a E l β ty ot mc T) := by
  constructor
  iintro H
  iapply fupd_typed_read_end a E l β ty ot mc T
  imod H with H
  imodintro; iexact H
@[li_instance] instance (priority := 1001 - 0) is_except_0_typed_write_end (a : Bool) (E : CoPset) (v1 : val) (ty1 : RefinedType GF) (l2 : loc)
    (β2 : OwnState) (ty2 : RefinedType GF) (ot : op_type) (T : RefinedType GF → IProp GF) :
    IsExcept0 (typed_write_end a E ot v1 ty1 l2 β2 ty2 T) := by
  constructor
  iintro H
  iapply fupd_typed_write_end a E v1 ty1 l2 β2 ty2 ot T
  imod H with H
  imodintro; iexact H
end RefinedC.Typing
