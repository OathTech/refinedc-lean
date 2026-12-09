import RefinedC.Typing.FunctionCall

/-!
New installed-body assembly. FOLLOWED: RefinedC 2e89846b, typing/function.v:5–99
and caesium/lifting.v's wp_call, using the port's exact CallS substitution and
slot list. The source typed_function supplies the body; its return continuation
uses the same wp_return_slots cleanup as the transcribed full call rule.
This is an internal WP theorem; physical initialization is a separate obligation.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

def installedFrame (fn : function) (lsa lsv : List loc) : runtime_function :=
  ⟨subst_function ((fn.f_args.map Prod.fst ++ fn.f_local_vars.map Prod.fst).zip
    ((lsa ++ lsv).map val_of_loc)) fn,
    lsa.zip (fn.f_args.map Prod.snd) ++ lsv.zip (fn.f_local_vars.map Prod.snd)⟩

def functionPost {A : Type} (fp : A → FnParams GF) (x : A) (v : val) : IProp GF :=
  iprop(∃ y, ((fp x).fp_fr y).fr_rty.ty_own_val v ∗ ((fp x).fp_fr y).fr_R)

private theorem forall_lengths {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | @cons _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

private theorem slots_zip (ls : List loc) (ps : List (var_name × layout)) :
    ([∗list] l;p ∈ ls;ps, heap_mapsto_layout (GF := GF) l 1 p.2) ⊢
    [∗list] p ∈ ls.zip (ps.map Prod.snd), heap_mapsto_layout p.1 1 p.2 := by
  induction ls generalizing ps with
  | nil => simp only [List.zip_nil_left, BigSepL.bigSepL_nil.to_eq]; iintro _; itrivial
  | cons l ls ih =>
    cases ps with
    | nil => simp only [List.map_nil, List.zip_nil_right, BigSepL.bigSepL_nil.to_eq]; iintro _; itrivial
    | cons p ps =>
      simp only [List.map_cons, List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq, BigSepL2.bigSepL2_cons.to_eq]
      iintro ⟨Hl, Hls⟩; iframe Hl
      iapply ih ps $$ Hls

theorem typed_installed_wp {A : Type} (fn : function) (fp : A → FnParams GF) (x : A)
    (lsa : LocVec (fp x).fp_atys.length) (lsv : LocVec fn.f_local_vars.length) :
    typed_function fn fp -∗
    ([∗list] l;ty ∈ lsa.val;(fp x).fp_atys, ty.ty_own .Own l) -∗
    ([∗list] l;p ∈ lsv.val;fn.f_local_vars, (uninit p.2).ty_own .Own l) -∗ (fp x).fp_Pa -∗
    ([∗list] p ∈ (installedFrame fn lsa.val lsv.val).rf_locs, freeable p.1 p.2.ly_size StackAlloc) -∗
    WP (to_rtstmt (installedFrame fn lsa.val lsv.val) (Goto fn.f_init)) {{ functionPost fp x }} := by
  iintro Hfn Ha Hv HP Hfree
  unfold typed_function
  icases Hfn $$ %x with ⟨%hargs, #Hbody⟩
  ihave Hbody := Hbody $$ %lsa %lsv [Ha Hv HP]
  · iframe Ha Hv HP
  · unfold introduce_typed_stmt typed_stmt stmt_wp
    have hlen : (lsa.val ++ lsv.val).length = (fn.f_args ++ fn.f_local_vars).length := by
      simp only [List.length_append, lsa.property, lsv.property, forall_lengths hargs]
    iapply Hbody $$ %hlen %(functionPost fp x) %(installedFrame fn lsa.val lsv.val) %rfl
    iintro %v Hpost
    unfold typed_stmt_post_cond
    icases Hpost with ⟨%ty, Hv, Hslots, Hret⟩
    unfold fn_ret_prop
    imod Hret $$ Hv with ⟨%y, Hv, HR, _⟩
    iapply wp_return_slots $$ [Hslots Hfree] [Hv HR]
    · dsimp only [installedFrame]
      rw [BigSepL.bigSepL_sep_eqv.to_eq]
      iframe Hfree
      rw [BigSepL.bigSepL_append.to_eq]
      have hla : lsa.val.length = fn.f_args.length := lsa.property.trans (forall_lengths hargs)
      isimp only [(BigSepL2.bigSepL2_append (l1a := lsa.val) (l2a := fn.f_args) (Or.inl hla)).to_eq] at Hslots
      icases Hslots with ⟨Ha, Hv⟩
      isplitl [Ha]
      · iapply slots_zip lsa.val fn.f_args $$ Ha
      · iapply slots_zip lsv.val fn.f_local_vars $$ Hv
    · inext
      unfold functionPost
      iexists y; iframe Hv HR

end RefinedC.Typing
