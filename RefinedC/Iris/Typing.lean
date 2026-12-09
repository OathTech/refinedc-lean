import RefinedC.Iris.IntType
import RefinedC.Iris.StmtLifting
import RefinedC.Iris.HeapFacts

/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v:66–69, 96–102,
1082–1089, 1224–1232; typing/int.v:81–91; typing/bytes.v:207–224 (BSD).
The return rule below is the empty-slot specialization. Slot ownership is
the layout predicate of caesium/ghost_state.v, unchanged by the specialization.
-/

namespace RefinedC.Iris
open RefinedC.Caesium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

/-- programs.v:66: what holds when a function body returns the value `v`: `v` has some type `ty`, the frame's slots
`ls` are owned again at their layouts (the return frees them), and the continuation `R v ty` holds. -/
def typed_stmt_post_cond (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) (v : val) : IProp GF := iprop%
  ∃ ty, ty.ty_own_val v ∗
    ([∗list] l;p ∈ ls;(fn.f_args ++ fn.f_local_vars), heap_mapsto_layout l 1 p.2) ∗ R v ty

/-- programs.v:68: `typed_stmt`. The typing judgement for a statement: in the function `fn` with frame slots `ls` and
blocks `Q`, executing `s` is safe (`stmt_wp`), and if it returns then `typed_stmt_post_cond fn ls R` holds of the
returned value. A function proof has one such goal per block that `split_blocks` leaves. -/
def typed_stmt (s : stmt) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) : IProp GF := iprop%
  ⌜ls.length = (fn.f_args ++ fn.f_local_vars).length⌝ -∗
    stmt_wp ⊤ Q (typed_stmt_post_cond fn ls R) s

/-- programs.v:96: `typed_val_expr`. The typing judgement for an expression: `e` evaluates safely to a value `v` of
some type `ty` for which the continuation `T v ty` holds. `T` stands for the rest of the derivation: the judgements
are in continuation-passing style, and a typing rule is an entailment whose conclusion is a judgement. -/
def typed_val_expr (e : expr) (T : val → RefinedType GF → IProp GF) : IProp GF := iprop%
  ∀ Φ, (∀ v ty, ty.ty_own_val v -∗ T v ty -∗ Φ v) -∗ WP (to_rtexpr e) {{ Φ }}

/-- programs.v:100: `typed_value`. The value `v` has some type `ty` for which the continuation `T ty` holds; the
judgement that `typed_val_expr (Val v)` reduces to (`type_val`). -/
def typed_value (v : val) (T : RefinedType GF → IProp GF) : IProp GF := iprop%
  ∃ ty, ty.ty_own_val v ∗ T ty

theorem type_val (v : val) (T : val → RefinedType GF → IProp GF) :
    typed_value v (T v) ⊢ typed_val_expr (Val v) T := by
  unfold typed_value typed_val_expr
  iintro ⟨%ty, Hv, HT⟩ %Φ HΦ
  iapply wp_value (Expr := runtime_expr) (e := to_rtexpr (Val v)) (v := v)
    ⟨by change of_val v = _; simp only [to_rtexpr, of_val]⟩
  iapply HΦ $$ Hv HT

theorem i2v_decode (n : Int) (it : int_type) (hn : n ∈ it) :
    val_to_Z (i2v n it) it = some n := by
  obtain ⟨v, hv⟩ := val_of_Z_is_Some none it n hn
  simpa only [i2v, hv, Option.getD_some] using val_to_of_Z n it v none hv

theorem type_val_int (n : Int) (it : int_type) (T : RefinedType GF → IProp GF) :
    ⌜n ∈ it⌝ ∗ T (n @@ int it) ⊢ typed_value (i2v n it) T := by
  unfold typed_value
  iintro ⟨%hn, HT⟩
  iexists n @@ int it
  iframe HT
  exact pure_intro (i2v_decode n it hn)

theorem type_goto (Q : gmap label stmt) (b : label) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) (s : stmt) (hQ : Q !! b = some s) :
    typed_stmt s fn ls R Q ⊢ typed_stmt (Goto b) fn ls R Q := by
  unfold typed_stmt
  iintro Hs %hlen
  iapply stmt_goto Q _ b s hQ
  iintro !>
  iapply Hs $$ %hlen

theorem wp_return_bind (rf : runtime_function) (e : expr) (Φ : val → IProp GF) :
    WP (to_rtexpr e) {{ v, WP (to_rtstmt rf (Return (Val v))) {{ Φ }} }} ⊢
      WP (to_rtstmt rf (Return e)) {{ Φ }} := by
  have h := wp_bind (EvContext.fill [StmtCtx ReturnCtx rf]) (e := to_rtexpr e) (Φ := Φ)
    (s := .NotStuck) (E := ⊤)
  simpa only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
    lang_fill_item, stmt_fill_item, to_rtstmt, to_rtexpr, ToVal.ofVal,
    EctxItemLanguage.instEctxLanguage, EctxLanguage.instLanguage, instLanguage, of_val] using h

theorem type_return_nil (Q : gmap label stmt) (e : expr) (fn : function)
    (R : val → RefinedType GF → IProp GF) (hargs : fn.f_args = []) (hlocals : fn.f_local_vars = []) :
    typed_val_expr e R ⊢ typed_stmt (Return e) fn [] R Q := by
  unfold typed_val_expr typed_stmt stmt_wp
  iintro He _ %Φ %rf _ Hret
  iapply wp_return_bind
  iapply He
  iintro %v %ty Hv HR
  iapply Hret
  unfold typed_stmt_post_cond
  iexists ty
  rw [hargs, hlocals]
  simp only [List.nil_append]
  iframe
  iapply BigSepL2.bigSepL2_nil.mpr
  itrivial

end RefinedC.Iris
