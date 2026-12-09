import RefinedC.Typing.ProgramJudgements
import RefinedC.Typing.ProgramContext
import RefinedC.Iris.ExprBind
import RefinedC.Iris.tactics

/-!
FOLLOWED: RefinedC 2e89846b, typing/programs.v:204–330,332–339,
385–389,1398–1422,1446–1464,1508–1534 (BSD).
The place judgment's rules and the read/write/address rules as upstream states them (the place contexts,
`typed_place` and `TypedPlace` themselves are `ProgramJudgements.lean`'s, beside the other
judgements and classes, as programs.v holds them: the `[instance …]` elaborator's hook needs them there),
through `find_in_context (FindLoc l)`. `IntoPlaceCtx` instances come from
`find_place_ctx` over `W.expr` (`RefinedC/Iris/tactics.lean`), its correctness
lemma and the `solve_into_place_ctx` tactic, as upstream's (upstream's
`Hint Extern` is invoked by hand, see the tactic).
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic

variable {GF : BundledGFunctors} [TypeG GF]

theorem place_to_wp_app (K1 K2 : List (place_ectx_item GF)) (Φ : loc → IProp GF) :
    place_to_wp (K1 ++ K2) Φ = place_to_wp K1 (place_to_wp K2 Φ) := by
  exact List.foldr_append

private theorem loc_wp_mono (e : runtime_expr) (Φ1 Φ2 : loc → IProp GF) :
    WP e {{ v, ∃ l, ⌜v = val_of_loc l⌝ ∗ Φ1 l }} -∗
    (∀ l, Φ1 l -∗ Φ2 l) -∗ WP e {{ v, ∃ l, ⌜v = val_of_loc l⌝ ∗ Φ2 l }} := by
  iintro HP HΦ
  iapply wp_wand $$ HP [HΦ]
  iintro %v ⟨%l, %hv, H⟩
  iexists l
  iframe %hv
  iapply HΦ $$ H

theorem place_item_to_wp_mono (Ki : place_ectx_item GF) (Φ1 Φ2 : loc → IProp GF) (l : loc) :
    place_item_to_wp Ki Φ1 l -∗ (∀ l, Φ1 l -∗ Φ2 l) -∗ place_item_to_wp Ki Φ2 l := by
  cases Ki <;> dsimp only [place_item_to_wp]
  all_goals iintro HP HΦ
  all_goals first
    | (iintro Hv; ihave HP := HP $$ Hv; iapply loc_wp_mono $$ HP HΦ)
    | iapply loc_wp_mono $$ HP HΦ

theorem place_to_wp_mono (K : List (place_ectx_item GF)) (Φ1 Φ2 : loc → IProp GF) (l : loc) :
    place_to_wp K Φ1 l -∗ (∀ l, Φ1 l -∗ Φ2 l) -∗ place_to_wp K Φ2 l := by
  induction K generalizing l with
  | nil => dsimp only [place_to_wp, List.foldr_nil]; iintro H HΦ; iapply HΦ $$ H
  | cons Ki K ih =>
    dsimp only [place_to_wp, List.foldr_cons]
    iintro H HΦ
    iapply place_item_to_wp_mono $$ H [HΦ]
    iintro %l' H
    dsimp only [place_to_wp] at ih
    iapply ih l' $$ H HΦ

theorem place_to_wp_fupd (K : List (place_ectx_item GF)) (Φ : loc → IProp GF) (l : loc) :
    ((|={⊤}=> Φ l) -∗ Φ l) -∗ (|={⊤}=> place_to_wp K Φ l) -∗ place_to_wp K Φ l := by
  cases K with
  | nil => dsimp only [place_to_wp, List.foldr_nil]; iintro H HΦ; iapply H $$ HΦ
  | cons Ki K =>
    cases Ki <;> dsimp only [place_to_wp, List.foldr_cons, place_item_to_wp]
    all_goals iintro _ H
    all_goals first
      | (iintro Hv; iapply fupd_wp; imod H with H; iapply H $$ Hv)
      | (iapply fupd_wp; iexact H)

/-- programs.v:257. -/
def find_place_ctx : W.expr → Option ((List (place_ectx_item GF) → loc → IProp GF) → IProp GF)
  | .Loc l => some (fun T => T [] l)
  | .Deref o ot mc e => find_place_ctx e >>= fun T' => some (fun T => T' (fun K l => T (K ++ [.DerefPCtx o ot mc]) l))
  | .GetMember e sl m => find_place_ctx e >>= fun T' => some (fun T => T' (fun K l => T (K ++ [.GetMemberPCtx sl m]) l))
  | .GetMemberUnion e ul m =>
    find_place_ctx e >>= fun T' => some (fun T => T' (fun K l => T (K ++ [.GetMemberUnionPCtx ul m]) l))
  | .AnnotExpr n x e => find_place_ctx e >>= fun T' => some (fun T => T' (fun K l => T (K ++ [.AnnotExprPCtx n x]) l))
  | .LocInfoE _ e => find_place_ctx e
  -- Here we use the power of having a continuation available to add a typed_val_expr. It is important that this
  -- happens before we get to place_to_wp_mono since we will need to give up ownership of the root of the place
  -- expression once we hit it. This allows us to support e.g. a[a[0]].
  | .BinOp op ot .PtrOp e1 e2 => find_place_ctx e2 >>= fun T' => some (fun T =>
      typed_val_expr (W.to_expr e1) (fun v ty => T' (fun K l => T (K ++ [.BinOpPCtx op ot v ty]) l)))
  | .UnOp op .PtrOp e => find_place_ctx e >>= fun T' => some (fun T => T' (fun K l => T (K ++ [.UnOpPCtx op]) l))
  -- TODO: Is the existential quantifier here a good idea or should this be a fullblown judgment?
  | .UnOp op (.IntOp it) e => some (fun T => typed_val_expr (UnOp op (IntOp it) (W.to_expr e))
      (fun v ty => iprop(ty.ty_own_val v -∗ ∃ l, ⌜v = val_of_loc l⌝ ∗ T [] l)))
  | .LValue e => some (fun T => typed_val_expr (W.to_expr e)
      (fun v ty => iprop(ty.ty_own_val v -∗ ∃ l, ⌜v = val_of_loc l⌝ ∗ T [] l)))
  | _ => none

class IntoPlaceCtx (e : expr) (T : (List (place_ectx_item GF) → loc → IProp GF) → IProp GF) : Prop where
  into_place_ctx (Φ : val → IProp GF) (Φ' : List (place_ectx_item GF) → loc → IProp GF) :
    ⊢ T Φ' -∗ (∀ K l, Φ' K l -∗ place_to_wp K (fun l => Φ (val_of_loc l)) l) -∗ WP (to_rtexpr e) {{ Φ }}

/-- Proof tooling (not an item): `wp_bind` through one reflected context item, by `W.ectx_item_correct` (upstream's
`wp_bind` tactic is that lemma over `W.find_expr_fill`). -/
private theorem wp_bind_item (K : W.ectx_item) (e e' : W.expr) (he : W.fill_item K e = e') (Φ : val → IProp GF) :
    WP (to_rtexpr (W.to_expr e)) {{ v, WP (to_rtexpr (W.to_expr (W.fill_item K (.Val v)))) {{ Φ }} }} ⊢
      WP (to_rtexpr (W.to_expr e')) {{ Φ }} := by
  subst he
  obtain ⟨Ks', h⟩ := W.ectx_item_correct [K]
  have h' : ∀ e, to_rtexpr (W.to_expr (W.fill_item K e)) = EvContext.fill Ks' (to_rtexpr (W.to_expr e)) := h
  simp only [h']
  have hb := wp_bind (EvContext.fill Ks') (e := to_rtexpr (W.to_expr e)) (s := .NotStuck) (E := ⊤) (Φ := Φ)
  simpa only [W.to_expr, to_rtexpr, ToVal.ofVal, of_val] using hb

/-- programs.v:283 (`Section find_place_ctx_correct`). -/
theorem find_place_ctx_correct (e : W.expr) (T : (List (place_ectx_item GF) → loc → IProp GF) → IProp GF) :
    find_place_ctx e = some T → IntoPlaceCtx (W.to_expr e) T := by
  induction e using W.expr_ind generalizing T
  all_goals intro h
  case hLoc l =>
    simp only [find_place_ctx, Option.some.injEq] at h
    subst h
    exact ⟨fun Φ Φ' => by
      iintro HT HΦ
      simp only [W.to_expr]
      iapply wp_value (Expr := runtime_expr) (e := to_rtexpr (Val (val_of_loc l))) (v := val_of_loc l)
        ⟨by change of_val (val_of_loc l) = _; simp only [of_val, to_rtexpr]⟩
      have hh : place_to_wp [] (fun l => Φ (val_of_loc l)) l = Φ (val_of_loc l) := rfl
      rw [← hh]
      iapply HΦ $$ HT⟩
  case hDeref o ot mc e ih =>
    simp only [find_place_ctx, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨T', hT', rfl⟩ := h
    have IH := ih T' hT'
    exact ⟨fun Φ Φ' => by
      iintro HT HΦ
      iapply wp_bind_item (K := .DerefCtx o ot mc) (e := e) (e' := .Deref o ot mc e) rfl
      simp only [W.fill_item, W.to_expr]
      iapply IH.into_place_ctx $$ HT [HΦ]
      iintro %K %l HT
      ihave H := HΦ $$ %(K ++ [.DerefPCtx o ot mc]) %l HT
      isimp only [place_to_wp_app] at H
      iapply place_to_wp_mono $$ H [ ]
      iintro %l' H
      isimp only [place_to_wp, List.foldr_cons, List.foldr_nil, place_item_to_wp] at H
      iapply wp_wand $$ H [ ]
      iintro %v ⟨%l'', %hv, H⟩
      subst v; iexact H⟩
  case hGetMember e sl m ih =>
    simp only [find_place_ctx, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨T', hT', rfl⟩ := h
    have IH := ih T' hT'
    exact ⟨fun Φ Φ' => by
      iintro HT HΦ
      iapply wp_bind_item (K := .GetMemberCtx sl m) (e := e) (e' := .GetMember e sl m) rfl
      simp only [W.fill_item, W.to_expr]
      iapply IH.into_place_ctx $$ HT [HΦ]
      iintro %K %l HT
      ihave H := HΦ $$ %(K ++ [.GetMemberPCtx sl m]) %l HT
      isimp only [place_to_wp_app] at H
      iapply place_to_wp_mono $$ H [ ]
      iintro %l' H
      isimp only [place_to_wp, List.foldr_cons, List.foldr_nil, place_item_to_wp] at H
      iapply wp_wand $$ H [ ]
      iintro %v ⟨%l'', %hv, H⟩
      subst v; iexact H⟩
  case hGetMemberUnion e ul m ih =>
    simp only [find_place_ctx, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨T', hT', rfl⟩ := h
    have IH := ih T' hT'
    exact ⟨fun Φ Φ' => by
      iintro HT HΦ
      iapply wp_bind_item (K := .GetMemberUnionCtx ul m) (e := e) (e' := .GetMemberUnion e ul m) rfl
      simp only [W.fill_item, W.to_expr]
      iapply IH.into_place_ctx $$ HT [HΦ]
      iintro %K %l HT
      ihave H := HΦ $$ %(K ++ [.GetMemberUnionPCtx ul m]) %l HT
      isimp only [place_to_wp_app] at H
      iapply place_to_wp_mono $$ H [ ]
      iintro %l' H
      isimp only [place_to_wp, List.foldr_cons, List.foldr_nil, place_item_to_wp] at H
      iapply wp_wand $$ H [ ]
      iintro %v ⟨%l'', %hv, H⟩
      subst v; iexact H⟩
  case hAnnotExpr n A a e ih =>
    simp only [find_place_ctx, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨T', hT', rfl⟩ := h
    have IH := ih T' hT'
    exact ⟨fun Φ Φ' => by
      iintro HT HΦ
      iapply wp_bind_item (K := .AnnotExprCtx n a) (e := e) (e' := .AnnotExpr n a e) rfl
      simp only [W.fill_item, W.to_expr]
      iapply IH.into_place_ctx $$ HT [HΦ]
      iintro %K %l HT
      ihave H := HΦ $$ %(K ++ [.AnnotExprPCtx n a]) %l HT
      isimp only [place_to_wp_app] at H
      iapply place_to_wp_mono $$ H [ ]
      iintro %l' H
      isimp only [place_to_wp, List.foldr_cons, List.foldr_nil, place_item_to_wp] at H
      iapply wp_wand $$ H [ ]
      iintro %v ⟨%l'', %hv, H⟩
      subst v; iexact H⟩
  case hLocInfoE a e ih =>
    simp only [find_place_ctx] at h
    have IH := ih T h
    exact ⟨fun Φ Φ' => by simp only [W.to_expr, LocInfo]; exact IH.into_place_ctx Φ Φ'⟩
  case hBinOp op ot1 ot2 e1 e2 ih1 ih2 =>
    cases ot2 with
    | PtrOp =>
      simp only [find_place_ctx, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨T', hT', rfl⟩ := h
      have IH := ih2 T' hT'
      exact ⟨fun Φ Φ' => by
        iintro HT HΦ
        iapply wp_bind_item (K := .BinOpLCtx op ot1 .PtrOp e2) (e := e1) (e' := .BinOp op ot1 .PtrOp e1 e2) rfl
        simp only [W.fill_item]
        unfold typed_val_expr
        iapply HT
        iintro %v %ty Hv HT
        iapply wp_bind_item (K := .BinOpRCtx op ot1 .PtrOp v) (e := e2)
          (e' := .BinOp op ot1 .PtrOp (.Val v) e2) rfl
        simp only [W.fill_item, W.to_expr]
        iapply IH.into_place_ctx $$ HT [Hv HΦ]
        iintro %K %l HT
        ihave H := HΦ $$ %(K ++ [.BinOpPCtx op ot1 v ty]) %l HT
        isimp only [place_to_wp_app] at H
        iapply place_to_wp_mono $$ H [Hv]
        iintro %l' H
        isimp only [place_to_wp, List.foldr_cons, List.foldr_nil, place_item_to_wp] at H
        ihave H := H $$ Hv
        iapply wp_wand $$ H [ ]
        iintro %v' ⟨%l'', %hv, H⟩
        subst v'; iexact H⟩
    | BoolOp => nomatch h
    | IntOp it => nomatch h
    | StructOp sl ots => nomatch h
    | UntypedOp ly => nomatch h
  case hUnOp op ot e ih =>
    cases ot with
    | PtrOp =>
      simp only [find_place_ctx, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨T', hT', rfl⟩ := h
      have IH := ih T' hT'
      exact ⟨fun Φ Φ' => by
        iintro HT HΦ
        iapply wp_bind_item (K := .UnOpCtx op .PtrOp) (e := e) (e' := .UnOp op .PtrOp e) rfl
        simp only [W.fill_item, W.to_expr]
        iapply IH.into_place_ctx $$ HT [HΦ]
        iintro %K %l HT
        ihave H := HΦ $$ %(K ++ [.UnOpPCtx op]) %l HT
        isimp only [place_to_wp_app] at H
        iapply place_to_wp_mono $$ H [ ]
        iintro %l' H
        isimp only [place_to_wp, List.foldr_cons, List.foldr_nil, place_item_to_wp] at H
        iapply wp_wand $$ H [ ]
        iintro %v ⟨%l'', %hv, H⟩
        subst v; iexact H⟩
    | IntOp it =>
      simp only [find_place_ctx, Option.some.injEq] at h
      subst h
      exact ⟨fun Φ Φ' => by
        iintro HT HΦ
        simp only [W.to_expr]
        unfold typed_val_expr
        iapply HT
        iintro %v %ty Hv HT
        icases HT $$ Hv with ⟨%l, %hv, HT⟩
        subst v
        have hh : place_to_wp [] (fun l => Φ (val_of_loc l)) l = Φ (val_of_loc l) := rfl
        rw [← hh]
        iapply HΦ $$ HT⟩
    | BoolOp => nomatch h
    | StructOp sl ots => nomatch h
    | UntypedOp ly => nomatch h
  case hLValue e ih =>
    simp only [find_place_ctx, Option.some.injEq] at h
    subst h
    exact ⟨fun Φ Φ' => by
      iintro HT HΦ
      simp only [W.to_expr, LValue]
      unfold typed_val_expr
      iapply HT
      iintro %v %ty Hv HT
      icases HT $$ Hv with ⟨%l, %hv, HT⟩
      subst v
      have hh : place_to_wp [] (fun l => Φ (val_of_loc l)) l = Φ (val_of_loc l) := rfl
      rw [← hh]
      iapply HΦ $$ HT⟩
  all_goals nomatch h

-- Upstream's ssreflect `id` is notation for a lambda (ssrfun.v), not a
-- constant: keep beta reduction available to the protected equality solver.
theorem type_place_id (l : loc) (ty : RefinedType GF) (β : OwnState)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    T l β ty (fun ty' => ty') (fun _ => iprop(True)) ⊢ typed_place [] l β ty T := by
  unfold typed_place
  dsimp only [place_to_wp, List.foldr_nil]
  iintro HT %Φ Hl HΦ
  imodintro
  iapply HΦ $$ Hl [ ] HT
  iintro %ty' Hl
  imodintro; iframe Hl

theorem typed_place_subsume' (K : List (place_ectx_item GF)) (l : loc) (ty1 : RefinedType GF) (β : OwnState)
    (T : loc → OwnState → RefinedType GF → (RefinedType GF → RefinedType GF) →
      (RefinedType GF → IProp GF) → IProp GF) :
    (ty1.ty_own β l -∗ ∃ ty2, ty2.ty_own β l ∗ typed_place K l β ty2 T) ⊢ typed_place K l β ty1 T := by
  unfold typed_place
  iintro Hsub %Φ Hl HΦ
  icases Hsub $$ Hl with ⟨%ty2, Hl, HP⟩
  iapply HP $$ Hl HΦ

theorem type_read (T : val → RefinedType GF → IProp GF)
    (T' : (List (place_ectx_item GF) → loc → IProp GF) → IProp GF)
    (e : expr) (ot : op_type) (a mc : Bool) [HT' : IntoPlaceCtx e T'] :
    T' (fun K l => find_in_context (FindLoc l) (fun (β1, ty1) =>
      typed_place K l β1 ty1 (fun l2 β2 ty2 typ R =>
        typed_read_end a ⊤ l2 β2 ty2 ot mc (fun v ty2' ty3 =>
          iprop((typ ty2').ty_own β1 l -∗ R ty2' -∗ T v ty3))))) ⊢
    typed_read a e ot mc T := by
  unfold typed_read
  iintro HT %Φ HΦ
  iapply wp_fupd
  iapply HT'.into_place_ctx $$ HT [HΦ]
  iintro %K %l HP
  isimp only [find_in_context, FindLoc] at HP
  icases HP with ⟨%x, Hl, HP⟩
  obtain ⟨β1, ty1⟩ := x
  unfold typed_place
  iapply HP $$ Hl [HΦ]
  iintro %l2 %β2 %ty2 %typ %R Hl Hc HT
  iapply HΦ
  unfold typed_read_end
  imod HT $$ Hl with ⟨%q, %v, %ty3, Hly, Hsz, Hl, Hv, HT⟩
  imodintro
  iexists v, q, ty3
  iframe Hly Hsz Hl Hv
  iintro !> %st Hl Hv
  imod HT $$ %st Hl Hv with ⟨%ty', %ty4, Hv, Hl, HT⟩
  imod Hc $$ Hl with ⟨Hl, HR⟩
  imodintro
  iexists ty4
  iframe Hv
  iapply HT $$ Hl HR

theorem type_write (a : Bool) (ty : RefinedType GF) (T : IProp GF)
    (T' : (List (place_ectx_item GF) → loc → IProp GF) → IProp GF)
    (e : expr) (v : val) (ot : op_type) [HT' : IntoPlaceCtx e T'] :
    T' (fun K l => find_in_context (FindLoc l) (fun (β1, ty1) =>
      typed_place K l β1 ty1 (fun l2 β2 ty2 typ R =>
        typed_write_end a ⊤ ot v ty l2 β2 ty2 (fun ty3 =>
          iprop((typ ty3).ty_own β1 l -∗ R ty3 -∗ T))))) ⊢ typed_write a e ot v ty T := by
  unfold typed_write
  iintro HT %Φ HΦ
  iapply wp_fupd
  iapply HT'.into_place_ctx $$ HT [HΦ]
  iintro %K %l HP
  isimp only [find_in_context, FindLoc] at HP
  icases HP with ⟨%x, Hl, HP⟩
  obtain ⟨β1, ty1⟩ := x
  unfold typed_place
  iapply HP $$ Hl [HΦ]
  iintro %l2 %β2 %ty2 %typ %R Hl Hc HT
  iapply HΦ
  iintro Hv
  unfold typed_write_end
  imod HT $$ Hl Hv with ⟨Hsz, Hl, Hc2⟩
  imodintro
  iframe Hsz Hl
  iintro !> Hl
  imod Hc2 $$ Hl with ⟨%ty3, Hl, HT⟩
  imod Hc $$ Hl with ⟨Hl, HR⟩
  iapply HT $$ Hl HR

theorem type_addr_of_place (T : loc → OwnState → RefinedType GF → IProp GF)
    (T' : (List (place_ectx_item GF) → loc → IProp GF) → IProp GF)
    (e : expr) [HT' : IntoPlaceCtx e T'] :
    T' (fun K l => find_in_context (FindLoc l) (fun (β1, ty1) =>
      typed_place K l β1 ty1 (fun l2 β2 ty2 typ R =>
        typed_addr_of_end l2 β2 ty2 (fun β3 ty3 ty' =>
          iprop((typ ty').ty_own β1 l -∗ R ty' -∗ T l2 β3 ty3))))) ⊢ typed_addr_of e T := by
  unfold typed_addr_of
  iintro HT %Φ HΦ
  iapply wp_fupd
  iapply wp_fupd
  iapply HT'.into_place_ctx $$ HT [HΦ]
  iintro %K %l HP
  isimp only [find_in_context, FindLoc] at HP
  icases HP with ⟨%x, Hl, HP⟩
  obtain ⟨β1, ty1⟩ := x
  unfold typed_place
  iapply HP $$ Hl [HΦ]
  iintro %l2 %β2 %ty2 %typ %R Hl Hc HT
  unfold typed_addr_of_end
  imod HT $$ Hl with ⟨%β3, %ty3, %ty', Hty3, Hty', HT⟩
  imod Hc $$ Hty' with ⟨Hl, HR⟩
  imodintro
  iapply HΦ $$ Hty3 [Hl HR HT]
  iapply HT $$ Hl HR

/-- programs.v:1533: `[instance type_place_id]`, `| 20`. -/
@[reducible] def type_place_id_inst := [instance type_place_id]
attribute [instance 1001 - 20, li_instance] type_place_id_inst

open Lean Meta Elab Tactic in
/-- programs.v:332: `Ltac solve_into_place_ctx`, with upstream's control flow: on a goal `IntoPlaceCtx e T`, reflect
`e` by `W.of_expr`, `change` the goal to `IntoPlaceCtx (W.to_expr e') T` (`W.to_expr` is structural and reduces
definitionally, so Lean's checked `change` stands for upstream's `change_no_check`), `refine
(find_place_ctx_correct _ _ _)`, then upstream's `rewrite/=/W.to_expr/=; done` on the remaining `find_place_ctx e' =
some T` through the counterparts — ssreflect's `/=` the `simpl` counterpart, `/W.to_expr` the unfold counterpart on the goal
(`liRewrite (.unfoldSlash …)`, R6's ref: `W.to_expr` is `simpl never` on both sides, caesium `tactics.v:699`, so the
explicit unfold is what reduces the continuation's `W.to_expr e1` to the Caesium expression), `/=` again, then `done` —
which instantiates `T` with the continuation `W.to_expr`-free and β-reduced, as upstream's (a `rfl` closing the equation would instantiate `T` by unification with
`find_place_ctx`'s body spelling — `W.to_expr (…)` unreduced — a goal the `typed_val_expr` arm fails to
recognise on `t07_arrays`'s `permute`). programs.v:339's `Hint Extern 0 (IntoPlaceCtx _ _)
=> solve_into_place_ctx` is `into_place_ctx_hint` below, registered through the `li_hint_extern` table the search
engine reads; a hand derivation may still invoke the tactic (`haveI : IntoPlaceCtx e
T := by solve_into_place_ctx`). -/
scoped elab (name := solve_into_place_ctx) "solve_into_place_ctx" : tactic => withoutRecover do
  let g ← getMainGoal
  g.withContext do
    let t ← whnfR (← instantiateMVars (← g.getType))
    let_expr RefinedC.Typing.IntoPlaceCtx gf _ e T := t |
      liNoMatch m!"solve_into_place_ctx: the goal is not `IntoPlaceCtx _ _`"
    let gfstx ← Term.exprToSyntax gf
    let estx ← Term.exprToSyntax (← W.of_expr e)
    let tstx ← Term.exprToSyntax T
    liAbortToImplError "solve_into_place_ctx's change/refine" <|
      evalTactic (← `(tactic| (change IntoPlaceCtx (GF := $gfstx) (W.to_expr $estx) $tstx;
                               refine find_place_ctx_correct (GF := $gfstx) $estx $tstx ?_)))
  -- Upstream unfolds one encoder; Lean splits its nested recursion across
  -- expressions, lists and fields. Expose the entire continuation before search.
  liSimplTac
  liRewrite (.unfoldSlash #[``RefinedC.Iris.W.to_expr,
    ``RefinedC.Iris.W.to_expr_list, ``RefinedC.Iris.W.to_expr_fields])
  liSimplTac
  RefinedC.Lithium.done

open Lean Elab Tactic in
/-- programs.v:339: `Global Hint Extern 0 (IntoPlaceCtx _ _) => solve_into_place_ctx : typeclass_instances`;
single-success by its body (one reflection, one computation). -/
@[li_hint_extern 0 (IntoPlaceCtx _ _) : typeclass_instances, li_extern_single_success]
def into_place_ctx_hint : TacticM Unit := do evalTactic (← `(tactic| solve_into_place_ctx))




end RefinedC.Typing
