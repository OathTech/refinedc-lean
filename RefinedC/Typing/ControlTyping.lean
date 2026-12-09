import RefinedC.Typing.ProgramRules
import RefinedC.Iris.ControlLifting

/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v:1100–1179 (BSD).
Statement expression binding uses the port evaluation contexts. Access orders retain the source matches and evaluation order.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

theorem stmt_bind_expr (Q : gmap label stmt) (Ψ : val → IProp GF) (e : expr)
    (K : stmt_ectx) (plug : expr → stmt)
    (hp : ∀ (rf : runtime_function) (e : expr), to_rtstmt rf (plug e) = Stmt rf (stmt_fill_item K (to_rtexpr e))) :
    WP (to_rtexpr e) {{ v, stmt_wp ⊤ Q Ψ (plug (Val v)) }} ⊢ stmt_wp ⊤ Q Ψ (plug e) := by
  unfold stmt_wp
  iintro He %Φ %rf %hQ Hret
  rw [hp]
  have hb := wp_bind (EvContext.fill [StmtCtx K rf]) (e := to_rtexpr e) (Φ := Φ)
    (s := .NotStuck) (E := ⊤)
  simp only [fill_agrees, RefinedC.Caesium.fill, List.foldl_cons, List.foldl_nil,
    lang_fill_item] at hb
  iapply hb
  iapply wp_wand $$ He
  iintro %v H
  have heq : Stmt rf (stmt_fill_item K (ToVal.ofVal v)) = to_rtstmt rf (plug (Val v)) :=
    by simpa only [ToVal.ofVal, of_val, to_rtexpr] using (hp rf (Val v)).symm
  rw [heq]
  iapply H $$ %Φ %rf %hQ Hret

theorem type_if (Q : gmap label stmt) (ot : op_type) (join : Option label) (e : expr)
    (s1 s2 : stmt) (fn : function) (ls : List loc) (R : val → RefinedType GF → IProp GF) :
    typed_val_expr e (fun v ty => typed_if ot v (ty.ty_own_val v)
      (typed_stmt s1 fn ls R Q) (typed_stmt s2 fn ls R Q)) ⊢
      typed_stmt (IfS ot join e s1 s2) fn ls R Q := by
  unfold typed_val_expr typed_stmt
  iintro He %hlen
  iapply stmt_bind_expr Q _ e (IfSCtx ot join s1 s2) (fun e => IfS ot join e s1 s2) (fun _ _ => rfl)
  iapply He
  iintro %v %ty Hv Hs
  iapply fupd_stmt
  isimp only [typed_if] at Hs
  imod Hs $$ Hv with Hs
  cases ot with
  | BoolOp =>
    icases Hs with ⟨%b, %hv, Hs⟩
    imodintro
    iapply stmt_if_bool Q _ v s1 s2 b join hv
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals iapply Hs $$ %hlen
  | IntOp it =>
    icases Hs with ⟨%n, %hv, Hs⟩
    imodintro
    iapply stmt_if_int Q _ it join v s1 s2 n hv
    by_cases hn : n ≠ 0
    · isimp only [ite_eq_left hn] at Hs
      rw [ite_eq_left hn]
      iapply Hs $$ %hlen
    · isimp only [ite_eq_right hn] at Hs
      rw [ite_eq_right hn]
      iapply Hs $$ %hlen
  | PtrOp =>
    icases Hs with ⟨%l, %hv, Hpre, Hs⟩
    imodintro
    iapply stmt_if_ptr Q _ v s1 s2 l join hv $$ Hpre
    by_cases hn : l ≠ NULL_loc
    · isimp only [ite_eq_left hn] at Hs
      rw [ite_eq_left hn]
      iapply Hs $$ %hlen
    · isimp only [ite_eq_right hn] at Hs
      rw [ite_eq_right hn]
      iapply Hs $$ %hlen
  | StructOp _ _ => icases Hs with ⟨⟩
  | UntypedOp _ => icases Hs with ⟨⟩

theorem type_exprs (s : stmt) (e : expr) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) (Q : gmap label stmt) :
    typed_val_expr e (fun v ty => iprop(ty.ty_own_val v -∗ typed_stmt s fn ls R Q)) ⊢
      typed_stmt (ExprS e s) fn ls R Q := by
  unfold typed_val_expr typed_stmt
  iintro He %hlen
  iapply stmt_bind_expr Q _ e (ExprSCtx s) (fun e => ExprS e s) (fun _ _ => rfl)
  iapply He
  iintro %v %ty Hv Hs
  iapply stmt_exprs
  iapply step_fupd_intro Iris.Std.LawfulSet.empty_subset
  inext
  iapply Hs $$ Hv %hlen

theorem type_skips (s : stmt) (fn : function) (ls : List loc) (Q : gmap label stmt)
    (R : val → RefinedType GF → IProp GF) :
    (|={⊤}[∅]▷=> typed_stmt s fn ls R Q) ⊢ typed_stmt (SkipS s) fn ls R Q := by
  unfold typed_stmt
  iintro H %hlen
  iapply stmt_skip
  imod H
  imodintro; inext
  imod H
  imodintro; iapply H $$ %hlen

theorem type_skips' (s : stmt) (fn : function) (ls : List loc) (Q : gmap label stmt)
    (R : val → RefinedType GF → IProp GF) :
    typed_stmt s fn ls R Q ⊢ typed_stmt (SkipS s) fn ls R Q := by
  iintro H
  iapply type_skips
  iapply step_fupd_intro Iris.Std.LawfulSet.empty_subset
  inext; iexact H

theorem type_assign (ot : op_type) (e1 e2 : expr) (Q : gmap label stmt) (s : stmt)
    (fn : function) (ls : List loc) (R : val → RefinedType GF → IProp GF) (o : order) :
    typed_val_expr e2 (fun v ty => iprop(⌜match o with | Na2Ord => False | _ => True⌝ ∗
      typed_write (match o with | ScOrd => true | _ => false) e1 ot v ty (typed_stmt s fn ls R Q))) ⊢
      typed_stmt (Assign o ot e1 e2 s) fn ls R Q := by
  unfold typed_val_expr typed_stmt
  iintro He %hlen
  iapply stmt_bind_expr Q _ e2 (AssignRCtx o ot e1 s) (fun e => Assign o ot e1 e s) (fun _ _ => rfl)
  iapply He
  iintro %v %ty Hv ⟨%ho, He1⟩
  iapply stmt_bind_expr Q _ e1 (AssignLCtx o ot v s) (fun e => Assign o ot e (Val v) s) (fun _ _ => rfl)
  isimp only [typed_write] at He1
  iapply He1
  iintro %l HT
  cases o with
  | Na2Ord => exact ho.elim
  | ScOrd =>
    iapply stmt_assign Q _ (val_of_loc l) ot v s l ScOrd (Or.inl rfl) (val_to_of_loc l)
    imod HT $$ Hv with ⟨Hval, Hl, HT⟩
    simp only [↓reduceIte]
    imodintro; iframe Hval Hl
    inext; iintro Hl
    imod HT $$ Hl with Hs
    imodintro; iapply Hs $$ %hlen
  | Na1Ord =>
    iapply stmt_assign Q _ (val_of_loc l) ot v s l Na1Ord (Or.inr rfl) (val_to_of_loc l)
    imod HT $$ Hv with ⟨Hval, Hl, HT⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    imodintro; iframe Hval Hl
    inext; iintro Hl
    imod HT $$ Hl with Hs
    imodintro; iapply Hs $$ %hlen

theorem type_switch (Q : gmap label stmt) (it : int_type) (e : expr) (m : gmap Int Nat)
    (ss : List stmt) (default : stmt) (fn : function) (ls : List loc)
    (R : val → RefinedType GF → IProp GF) :
    typed_val_expr e (fun v ty => typed_switch v ty it m ss default fn ls R Q) ⊢
      typed_stmt (Switch it e m ss default) fn ls R Q := by
  unfold typed_val_expr typed_stmt
  iintro He %hlen
  iapply stmt_bind_expr Q _ e (SwitchCtx it m ss default) (fun e => Switch it e m ss default) (fun _ _ => rfl)
  iapply He
  iintro %v %ty Hv Hs
  isimp only [typed_switch] at Hs
  ihave ⟨%n, %hv, Hs⟩ := Hs $$ Hv
  ihave %hm : ⌜∀ i, m !! n = some i → is_Some (ss !! i)⌝ $$ [Hs]
  · iintro %i %hi
    isimp only [hi] at Hs
    icases Hs with ⟨%s, %hs, _⟩
    exact pure_intro ⟨s, hs⟩
  iapply stmt_switch Q _ v n ss default m it hv hm
  cases hm' : m !! n with
  | none =>
    dsimp only [Bind.bind, Option.bind, Option.getD]
    isimp only [typed_stmt] at Hs
    iapply Hs $$ %hlen
  | some i =>
    icases Hs with ⟨%s, %hs, Hs⟩
    dsimp only [Bind.bind, Option.bind]
    rw [hs]
    dsimp only [Option.getD]
    isimp only [typed_stmt] at Hs
    iapply Hs $$ %hlen

end RefinedC.Typing
