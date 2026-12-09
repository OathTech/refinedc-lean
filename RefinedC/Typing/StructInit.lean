import RefinedC.Typing.Struct
import RefinedC.Typing.ProgramJudgements
import RefinedC.Iris.ExprBind

/-!
FOLLOWED: RefinedC 2e89846b, typing/struct.v:363–407 (BSD).
The source syntax iterator becomes an explicit fold. The named-field equality
checks that skipping padding agrees with the source field_members iteration.
All field lookup and operation-type premises are retained; unnamed padding
contributes poison bytes and uninitialized value ownership. Prefix invariants
connect the evaluated value pieces to the complete struct value predicate.
-/

namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
variable {GF : BundledGFunctors} [TypeG GF]

private theorem reshape_app_exact {A : Type} (ns ms : List Nat) (v w : List A)
    (hv : v.length = sum_list ns) :
    reshape (ns ++ ms) (v ++ w) = reshape ns v ++ reshape ms w := by
  induction ns generalizing v with
  | nil =>
    have he : v = [] := List.length_eq_zero_iff.mp hv
    subst v
    simp only [List.nil_append, reshape]
  | cons n ns ih =>
    change v.length = n + sum_list ns at hv
    have hle : n ≤ v.length := by omega
    simp only [List.cons_append, reshape, List.take_append_of_le_length hle,
      List.drop_append_of_le_length hle]
    rw [ih (v.drop n) (by simp only [List.length_drop]; omega)]

private theorem sum_list_append (ns ms : List Nat) : sum_list (ns ++ ms) = sum_list ns + sum_list ms := by
  induction ns with
  | nil => simp only [List.nil_append, sum_list, List.sum_nil, Nat.zero_add]
  | cons n ns ih => simpa only [sum_list, List.sum_cons, List.cons_append, Nat.add_assoc] using congrArg (n + ·) ih

/-- Proof tooling (not an item): the fold over all members (padding skipped), equal to upstream's loop over
`field_members` by `typed_struct_fields_named`. -/
private def typed_struct_fields (fs : List (String × expr)) (ms : field_list)
    (T : List (RefinedType GF) → IProp GF) : List (RefinedType GF) → IProp GF :=
  ms.foldr (fun m cont tys => match m.1 with
    | none => cont tys
    | some n => iprop(∃ e, ⌜(list_to_map fs : gmap String expr) !! n = some e⌝ ∗
        typed_val_expr e (fun _ ty => iprop(⌜ty.ty_has_op_type (UntypedOp m.2) .MCNone⌝ ∗
          cont (tys ++ [ty]))))) T

private theorem typed_struct_fields_named (fs : List (String × expr)) (ms : field_list)
    (T : List (RefinedType GF) → IProp GF) :
    typed_struct_fields fs ms T = (field_members ms).foldr
      (fun m cont tys => iprop(∃ e, ⌜(list_to_map fs : gmap String expr) !! m.1 = some e⌝ ∗
        typed_val_expr e (fun _ ty => iprop(⌜ty.ty_has_op_type (UntypedOp m.2) .MCNone⌝ ∗
          cont (tys ++ [ty]))))) T := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨n,ly⟩ := m
    dsimp only [typed_struct_fields] at ih ⊢
    cases n <;> simp only [field_members, omap, List.filterMap_cons, Functor.map, Option.map, List.foldr_cons]
    · exact ih
    · rw [ih]
      simp only [field_members, omap, Functor.map, Option.map]

def struct_fields_wp (fs : List (String × expr)) (ms : field_list) (Φ : val → IProp GF) :
    List val → IProp GF :=
  ms.foldr (fun m cont vs => iprop(WP (to_rtexpr
    ((m.1 >>= fun n => (list_to_map fs : gmap String expr) !! n).getD
      (Val (replicate m.2.ly_size MPoison)))) {{ v, cont (vs ++ [v]) }}))
    (fun vs => Φ vs.flatten)

private theorem typed_struct_fields_wp (sl : struct_layout) (fs : List (String × expr))
    (T : val → RefinedType GF → IProp GF) (Φ : val → IProp GF) (ms s : field_list)
    (vs : List val) (tys : List (RefinedType GF))
    (hs : s ++ ms = sl.sl_members)
    (hc : (field_names s).length = tys.length)
    (hv : vs.flatten.length = sum_list ((s.map Prod.snd).map ly_size))
    (hvs : reshape ((s.map Prod.snd).map ly_size) vs.flatten = vs) :
    typed_struct_fields fs ms (fun tys => iprop(∀ v, T v (struct sl tys))) tys -∗
    ([∗list] v;ty ∈ vs;pad_struct s tys uninit, ty.ty_own_val v) -∗
    (∀ v ty, ty.ty_own_val v -∗ T v ty -∗ Φ v) -∗ struct_fields_wp fs ms Φ vs := by
  induction ms generalizing s vs tys with
  | nil =>
    simp only [List.append_nil] at hs
    subst s
    dsimp only [typed_struct_fields, struct_fields_wp, List.foldr_nil]
    iintro HT Hvs HΦ
    iapply HΦ $$ %(vs.flatten) %(struct sl tys) [Hvs] [HT]
    · dsimp only [struct]
      isplit
      · exact pure_intro hv
      iframe %hc
      rw [hvs]
      iexact Hvs
    · iapply HT
  | cons m ms ih =>
    obtain ⟨n,ly⟩ := m
    cases n with
    | some n =>
      dsimp only [typed_struct_fields, List.foldr_cons]
      iintro ⟨%e, %he, He⟩ Hvs HΦ
      dsimp only [struct_fields_wp, List.foldr_cons, Bind.bind, Option.bind]
      rw [he]
      dsimp only [Option.getD_some]
      unfold typed_val_expr
      iapply He
      iintro %v %ty Hv ⟨%hot, HT⟩
      ihave %hlen := ty.ty_size_eq (UntypedOp ly) .MCNone v hot $$ Hv
      change v.length = ly.ly_size at hlen
      have hs' : (s ++ [(some n,ly)]) ++ ms = sl.sl_members := by simpa only [List.append_assoc, List.singleton_append] using hs
      have hc' : (field_names (s ++ [(some n,ly)])).length = (tys ++ [ty]).length := by
        simpa [field_names, omap, List.filterMap_append, List.length_append] using hc
      have hv' : (vs ++ [v]).flatten.length = sum_list ((((s ++ [(some n,ly)]).map Prod.snd).map ly_size)) := by
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.length_append, List.map_append, List.map_cons, List.map_nil, sum_list_append]
        change vs.flatten.length + v.length = sum_list ((s.map Prod.snd).map ly_size) + ly.ly_size
        rw [hv, hlen]
      have hvs' : reshape ((((s ++ [(some n,ly)]).map Prod.snd).map ly_size)) (vs ++ [v]).flatten = vs ++ [v] := by
        simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        rw [reshape_app_exact _ _ _ _ hv, hvs]
        simp only [reshape, List.take_of_length_le (Nat.le_of_eq hlen)]
      have hh := ih (s ++ [(some n,ly)]) (vs ++ [v]) (tys ++ [ty]) hs' hc' hv' hvs'
      dsimp only [typed_struct_fields, struct_fields_wp, typed_val_expr, Bind.bind, Option.bind] at hh
      iapply hh $$ HT [Hvs Hv] HΦ
      rw [pad_struct_snoc_Some s n ly tys ty uninit hc, BigSepL2.bigSepL2_snoc.to_eq]
      iframe Hvs Hv
    | none =>
      dsimp only [typed_struct_fields, struct_fields_wp, List.foldr_cons, Bind.bind, Option.bind, Option.getD]
      iintro HT Hvs HΦ
      iapply wp_value (Expr := runtime_expr) (e := to_rtexpr (Val (replicate ly.ly_size MPoison)))
        (v := replicate ly.ly_size MPoison) ⟨by change of_val _ = _; simp only [of_val, to_rtexpr]⟩
      let v := replicate ly.ly_size MPoison
      have hlen : v.length = ly.ly_size := List.length_replicate
      have hs' : (s ++ [(none,ly)]) ++ ms = sl.sl_members := by simpa only [List.append_assoc, List.singleton_append] using hs
      have hc' : (field_names (s ++ [(none,ly)])).length = tys.length := by
        simpa only [field_names, omap, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          Option.map_none, List.append_nil] using hc
      have hv' : (vs ++ [v]).flatten.length = sum_list ((((s ++ [(none,ly)]).map Prod.snd).map ly_size)) := by
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.length_append, List.map_append, List.map_cons, List.map_nil, sum_list_append]
        change vs.flatten.length + v.length = sum_list ((s.map Prod.snd).map ly_size) + ly.ly_size
        rw [hv, hlen]
      have hvs' : reshape ((((s ++ [(none,ly)]).map Prod.snd).map ly_size)) (vs ++ [v]).flatten = vs ++ [v] := by
        simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        rw [reshape_app_exact _ _ _ _ hv, hvs]
        simp only [reshape, List.take_of_length_le (Nat.le_of_eq hlen)]
      have hh := ih (s ++ [(none,ly)]) (vs ++ [v]) tys hs' hc' hv' hvs'
      dsimp only [typed_struct_fields, struct_fields_wp, Bind.bind, Option.bind, Option.getD] at hh
      iapply hh $$ HT [Hvs] HΦ
      rw [pad_struct_snoc_None, BigSepL2.bigSepL2_snoc.to_eq]
      iframe Hvs
      dsimp only [uninit, bytewise]
      isplit
      · exact pure_intro hlen
      · exact pure_intro (fun _ _ => True.intro)

/-- struct.v:363, in upstream's syntax; the loop's `'(n, ly)` pattern binder is the pair `m` with its projections
(binder plumbing). -/
theorem type_struct_init_syn (sl : struct_layout) (fs : List (String × expr))
    (T : val → RefinedType GF → IProp GF) :
    typed_val_expr (StructInit sl fs) T :-
      tys ← iterate: (field_members sl.sl_members) with [] {{ m f tys,
        ∃ e, exhale ⌜(list_to_map fs : gmap String expr) !! m.1 = some e⌝;
        _, ty ← {typed_val_expr e};
        exhale ⌜ty.ty_has_op_type (UntypedOp m.2) .MCNone⌝;
        return f (tys ++ [ty])}};
      ∀ v, return T v (struct sl tys) := by
  liFromSyntaxProof
  rw [← typed_struct_fields_named fs sl.sl_members (fun tys => iprop(∀ v, T v (struct sl tys)))]
  unfold typed_val_expr
  iintro HT %Φ HΦ
  iapply wp_struct_init
  have h := typed_struct_fields_wp sl fs T Φ sl.sl_members [] [] [] rfl rfl rfl rfl
  dsimp only [struct_fields_wp] at h
  iapply h $$ HT [ ] HΦ
  simp only [pad_struct, BigSepL2.bigSepL2_nil.to_eq]
  itrivial

/-- struct.v:406: `Lemma type_struct_init : [type_from_syntax type_struct_init_syn]`. -/
theorem type_struct_init : [type_from_syntax type_struct_init_syn] := @type_struct_init_syn

end RefinedC.Typing
