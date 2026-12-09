import RefinedC.Typing.HeapTyping
import RefinedC.Typing.ProgramControl
import RefinedC.Typing.OwnedPointer
import RefinedC.Typing.ProgramRules

/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v (typed_read, typed_addr_of,
typed_write and type_use), typing/type.v (read/write endings), and
 typing/bytes.v:258–263 (void/type_void), BSD.
The direct-access rules are derived compositions for a value address and an owned
pointer. They do not replace the source's general typed_place rules.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

theorem type_read_at (l : loc) (β : OwnState) (ty : RefinedType GF) (ot : op_type)
    (a mc : Bool) (T : val → RefinedType GF → IProp GF) :
    ty.ty_own β l -∗
    typed_read_end a ⊤ l β ty ot mc (fun v ty' ty3 => iprop(ty'.ty_own β l -∗ T v ty3)) -∗
    typed_read a (Val (val_of_loc l)) ot mc T := by
  unfold typed_read typed_read_end
  iintro Hl Hend %Φ HΦ
  iapply wp_value (Expr := runtime_expr) (e := to_rtexpr (Val (val_of_loc l))) (v := val_of_loc l)
    ⟨by change of_val (val_of_loc l) = _; simp only [of_val, to_rtexpr]⟩
  iapply HΦ
  imod Hend $$ Hl with ⟨%q, %v, %ty3, Hly, Hsz, Hl, Hv, Hclose⟩
  imodintro
  iexists v, q, ty3
  iframe Hly Hsz Hl Hv
  iintro !> %st Hl Hv
  imod Hclose $$ %st Hl Hv with ⟨%ty', %ty4, Hv, Hl, HT⟩
  imodintro
  iexists ty4
  iframe Hv
  iapply HT $$ Hl

theorem type_use_move (l : loc) (ty : RefinedType GF) (ot : op_type) (mc : Bool)
    (hot : ty.ty_has_op_type ot .MCCopy) (T : val → RefinedType GF → IProp GF) :
    ty.ty_own .Own l -∗
    (∀ v, (uninit (ot_layout ot)).ty_own .Own l -∗ T v ty) -∗
    typed_val_expr (Deref Na1Ord ot mc (Val (val_of_loc l))) T := by
  iintro Hl HT
  have hu := type_use ot T (Val (val_of_loc l)) Na1Ord mc
  unfold Use at hu
  iapply hu
  isplit
  · exact pure_intro trivial
  · iapply type_read_at l .Own ty ot false mc T $$ Hl [HT]
    iapply type_read_move_copy ⊤ l ty ot mc false (hd := ⟨hot⟩)
    iexact HT

theorem type_use_copy (l : loc) (ty : RefinedType GF) [hc : Copyable ty] (ot : op_type) (mc : Bool)
    (hot : ty.ty_has_op_type ot .MCCopy) (T : val → RefinedType GF → IProp GF) :
    ty.ty_own .Own l -∗ (∀ v, ty.ty_own .Own l -∗ T v ty) -∗
    typed_val_expr (Deref Na1Ord ot mc (Val (val_of_loc l))) T := by
  iintro Hl HT
  have hu := type_use ot T (Val (val_of_loc l)) Na1Ord mc
  unfold Use at hu
  iapply hu
  isplit
  · exact pure_intro trivial
  · iapply type_read_at l .Own ty ot false mc T $$ Hl [HT]
    iapply type_read_copy false .Own l ty ot ⊤ mc (HC := copy_as_id_inst l .Own ty)
    iapply (.rfl : iprop(⌜ty.ty_has_op_type ot .MCCopy⌝ ∗ ⌜mtE ⊆ ⊤⌝ ∗ ∀ v, _) ⊢ _)
    isplit
    · exact pure_intro hot
    isplit
    · exact pure_intro CoPset.subseteq_top
    · iexact HT

theorem type_write_from_addr (a : Bool) (e : expr) (ot : op_type) (v : val)
    (ty : RefinedType GF) (T : IProp GF) :
    typed_addr_of e (fun l β ty2 => typed_write_end a ⊤ ot v ty l β ty2
      (fun ty3 => iprop(ty3.ty_own β l -∗ T))) ⊢ typed_write a e ot v ty T := by
  unfold typed_addr_of typed_write typed_write_end
  iintro Haddr %Φ HΦ
  iapply Haddr
  iintro %l %β %ty2 Hl Hend
  iapply HΦ
  iintro Hv
  imod Hend $$ Hl Hv with ⟨Hsz, Hl, Hclose⟩
  imodintro
  iframe Hsz Hl
  iintro !> Hl
  imod Hclose $$ Hl with ⟨%ty3, Hl, HT⟩
  imodintro
  iapply HT $$ Hl

theorem type_addr_of_ptr (e : expr) (T : loc → OwnState → RefinedType GF → IProp GF) :
    typed_val_expr e (fun v ty => iprop(ty.ty_own_val v -∗ ∃ p β child,
      ⌜v = val_of_loc p⌝ ∗ child.ty_own β p ∗ T p β child)) ⊢ typed_addr_of e T := by
  unfold typed_val_expr typed_addr_of
  iintro He %Φ HΦ
  iapply He
  iintro %v %ty Hv HT
  icases HT $$ Hv with ⟨%p, %β, %child, %he, Hp, HT⟩
  subst v
  iapply HΦ $$ Hp HT

def void : RefinedType GF := uninit void_layout

theorem type_void (T : RefinedType GF → IProp GF) :
    T void ⊢ typed_value VOID T := by
  unfold void
  unfold typed_value
  iintro HT
  iexists uninit void_layout
  iframe HT
  dsimp only [uninit, bytewise]
  isplit
  · exact pure_intro rfl
  · exact pure_intro (fun _ _ => True.intro)


/-- bytes.v:263. -/
@[reducible] def type_void_inst := [instance type_void]
attribute [instance 1001 - 0, li_instance] type_void_inst

theorem type_read_from_addr (a : Bool) (e : expr) (ot : op_type) (mc : Bool)
    (T : val → RefinedType GF → IProp GF) :
    typed_addr_of e (fun l β ty => typed_read_end a ⊤ l β ty ot mc
      (fun v ty' ty3 => iprop(ty'.ty_own β l -∗ T v ty3))) ⊢ typed_read a e ot mc T := by
  unfold typed_addr_of typed_read typed_read_end
  iintro Haddr %Φ HΦ
  iapply Haddr
  iintro %l %β %ty Hl Hend
  iapply HΦ
  imod Hend $$ Hl with ⟨%q,%v,%ty3,Hly,Hsz,Hl,Hv,Hclose⟩
  imodintro; iexists v,q,ty3
  iframe Hly Hsz Hl Hv
  iintro !> %st Hl Hv
  imod Hclose $$ %st Hl Hv with ⟨%ty',%ty4,Hv,Hl,HT⟩
  imodintro; iexists ty4
  iframe Hv
  iapply HT $$ Hl
end RefinedC.Typing
