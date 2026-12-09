import RefinedC.Typing.ArrayManagement
/-!
FOLLOWED: RefinedC 2e89846b, typing/array.v:747–893,922–941 (BSD).
Full owned/shared slice splitting, merging and subsumption; the three rules in upstream's `:-` form with their `where`
`CanSolve` class premises (`liFromSyntax` opens their proofs), the `[instance …]` definitions instances through `i2p` at
upstream's costs. List take/drop/set and byte bounds use port counterparts.
-/
namespace RefinedC.Typing
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [TypeG GF]
theorem split_array (β : OwnState) (p l : loc) (offs : Nat) (ly : layout) (ls : List (RefinedType GF)) :
    (array ly ls).ty_own β p -∗ (array_ptr ly p offs ls.length).ty_own β l -∗
      iprop((array ly (ls.take offs)).ty_own β p ∗ (array ly (ls.drop offs)).ty_own β l) := by
  dsimp only [array,array_ptr]
  iintro ⟨Hply,#Hb,H⟩ ⟨%hl,Hlly,%hi,_⟩
  have hn : offs ≤ ls.length := by omega
  have hlen : ls.length = offs + (ls.length - offs) := by omega
  have hsplit : loc_in_bounds (GF := GF) p (ly.ly_size * ls.length) ⊢
      iprop(loc_in_bounds p (ly.ly_size * offs) ∗
        loc_in_bounds (p offset{ly}ₗ (offs : Int)) (ly.ly_size * (ls.length - offs))) := by
    rw [show ly.ly_size * ls.length = ly.ly_size * offs + ly.ly_size * (ls.length - offs) from by rw [← Nat.mul_add,← hlen]]
    have he : p +ₗ ((ly.ly_size * offs : Nat) : Int) = p offset{ly}ₗ (offs : Int) := by
      simp only [offset_loc,Int.natCast_mul]
    rw [← he]
    exact (loc_in_bounds_split (GF := GF) p (ly.ly_size * offs) (ly.ly_size * (ls.length - offs))).mpr
  ihave ⟨Hb1,Hb2⟩ := hsplit $$ Hb
  ihave ⟨H1,H2⟩ := (BigSepL.bigSepL_take_drop (n := offs)).mp $$ H
  isplitl [Hply Hb1 H1]
  · rw [List.length_take,Nat.min_eq_left hn]; iframe Hply Hb1 H1
  · rw [hl,List.length_drop]
    iframe Hlly Hb2
    simp only [offset_loc_offset_loc,Int.natCast_add]
    iexact H2

theorem split_sized_array (β : OwnState) (p : loc) (ly : layout) (ls : List (RefinedType GF)) (len offs : Nat)
    (hwf : layout_wf ly) (hn : offs ≤ ls.length) :
    (sized_array ly ls len).ty_own β p ⊢ iprop((sized_array ly (ls.drop offs) (len - offs)).ty_own β (p offset{ly}ₗ (offs : Int)) ∗
      (sized_array ly (ls.take offs) offs).ty_own β p) := by
  rw [(sized_array_own ly ls len β p).to_eq]
  iintro ⟨H,%hlen⟩
  isimp only [array] at H
  icases H with ⟨%hly,#Hb,H⟩
  ihave Hptr : (array_ptr ly p offs ls.length).ty_own β (p offset{ly}ₗ (offs : Int)) $$ []
  · dsimp only [array_ptr]
    dsimp only [mk_array_layout,ly_mult]
    iframe Hb
    isplit; exact pure_intro rfl
    isplit; exact pure_intro (has_layout_loc_offset_loc p offs ly hwf hly)
    exact pure_intro ⟨Int.natCast_nonneg _,by omega⟩
  ihave ⟨H1,H2⟩ := split_array β p _ offs ly ls $$ [H] Hptr
  · dsimp only [array]; iframe Hb H %hly
  rw [(sized_array_own ly _ (len-offs) β _).to_eq,(sized_array_own ly _ offs β p).to_eq]
  iframe H1 H2
  isplit
  · exact pure_intro (by rw [List.length_drop,hlen])
  · exact pure_intro (by rw [List.length_take,Nat.min_eq_left hn])

theorem merge_sized_array_concat (β : OwnState) (p : loc) (ly : layout) (ls1 ls2 : List (RefinedType GF))
    (len offs : Nat) (hn : offs ≤ len) :
    (sized_array ly ls1 offs).ty_own β p -∗
      (sized_array ly ls2 (len-offs)).ty_own β (p offset{ly}ₗ (offs : Int)) -∗
      (sized_array ly (ls1 ++ ls2) len).ty_own β p := by
  dsimp only [sized_array]
  iintro ⟨Hly,%h1,Hb1,H1⟩ ⟨_,%h2,Hb2,H2⟩
  iframe Hly
  rw [List.length_append]
  isplit; exact pure_intro (by omega)
  isplitl [Hb1 Hb2]
  · rw [Nat.mul_add,← (loc_in_bounds_split p (ly.ly_size * ls1.length) (ly.ly_size * ls2.length)).to_eq]
    iframe Hb1
    rw [h1]
    have he : p +ₗ ((ly.ly_size * offs : Nat) : Int) = p offset{ly}ₗ (offs : Int) := by
      simp only [offset_loc,Int.natCast_mul]
    rw [he]; iexact Hb2
  · rw [BigSepL.bigSepL_append.to_eq]
    iframe H1
    simp only [offset_loc_offset_loc,Int.natCast_add,h1,Int.add_comm]
    iexact H2

theorem merge_sized_array (β : OwnState) (p : loc) (ly : layout) (ls : List (RefinedType GF)) (len offs : Nat)
    (hn : offs ≤ len) :
    (sized_array ly (ls.take offs) offs).ty_own β p -∗
      (sized_array ly (ls.drop offs) (len-offs)).ty_own β (p offset{ly}ₗ (offs : Int)) -∗
      (sized_array ly ls len).ty_own β p := by
  have h := merge_sized_array_concat (GF := GF) β p ly (ls.take offs) (ls.drop offs) len offs hn
  simpa only [List.take_append_drop] using h

private theorem sized_array_length (ly : layout) (ls : List (RefinedType GF)) (len : Nat) (β : OwnState) (l : loc) :
    (sized_array ly ls len).ty_own β l ⊢ ⌜ls.length = len⌝ := by
  dsimp only [sized_array]; iintro ⟨_,H,_⟩; iexact H

/-- array.v:826, in upstream's `:-` form with its `where` class premise `CanSolve (len2 < len1)`. -/
theorem subsume_sized_array_split {A : Type} (M : LiModal GF) (ly1 ly2 : layout)
    (tys1 : List (RefinedType GF)) (tys2 : A → List (RefinedType GF)) (len1 len2 : Nat) (l : loc) (β : OwnState)
    [hc : CanSolve (len2 < len1)] (T : A → IProp GF) :
    subsume ((sized_array ly1 tys1 len1).ty_own β l) M (fun x => (sized_array ly2 (tys2 x) len2).ty_own β l) T :-
      exhale ⌜layout_wf ly1⌝;
      exhale ⌜ly1 = ly2⌝;
      inhale (sized_array ly1 (tys1.drop len2) (len1 - len2)).ty_own β (l offset{ly1}ₗ (len2 : Int));
      inhale (sized_array ly1 (tys1.take len2) len2).ty_own β l;
      ‖M‖ ∃ x, exhale (sized_array ly2 (tys2 x) len2).ty_own β l;
      return T x := by
  liFromSyntaxProof
  have hn := hc.can_solve_proof
  unfold subsume
  iintro ⟨%hw,_,HT⟩ H
  ihave %hlen := sized_array_length ly1 tys1 len1 β l $$ H
  ihave ⟨H2,H1⟩ := split_sized_array β l ly1 tys1 len1 len2 hw (by omega) $$ H
  iapply HT $$ H2 H1
/-- array.v:852–853, `[instance subsume_sized_array_split]` at `| 10`. -/
@[reducible] def subsume_sized_array_split_inst := [instance subsume_sized_array_split]
attribute [instance 1001 - 10, li_instance] subsume_sized_array_split_inst

/-- array.v:922, in upstream's `:-` form with its `where` class premise `CanSolve (len1 ≤ len2)`. -/
theorem subsume_sized_array_merge {A : Type} (M : LiModal GF) (ly1 ly2 : layout)
    (tys1 : List (RefinedType GF)) (tys2 : A → List (RefinedType GF)) (len1 len2 : Nat) (l : loc) (β : OwnState)
    [hc : CanSolve (len1 ≤ len2)] (T : A → IProp GF) :
    subsume ((sized_array ly1 tys1 len1).ty_own β l) M (fun x => (sized_array ly2 (tys2 x) len2).ty_own β l) T :-
      exhale ⌜ly1 = ly2⌝;
      ∃ tys, exhale (sized_array ly1 tys (len2 - len1)).ty_own β (l offset{ly1}ₗ (len1 : Int));
      inhale (sized_array ly1 (tys1 ++ tys) len2).ty_own β l;
      ‖M‖ ∃ x, exhale (sized_array ly2 (tys2 x) len2).ty_own β l;
      return T x := by
  liFromSyntaxProof
  have hn := hc.can_solve_proof
  unfold subsume
  iintro ⟨_,%tys,H2,HT⟩ H1
  iapply HT
  iapply merge_sized_array_concat β l ly1 tys1 tys len2 len1 hn $$ H1 H2
/-- array.v:941–942, `[instance subsume_sized_array_merge]` at `| 10`. -/
@[reducible] def subsume_sized_array_merge_inst := [instance subsume_sized_array_merge]
attribute [instance 1001 - 10, li_instance] subsume_sized_array_merge_inst

/-- array.v:855, in upstream's `:-` form. -/
theorem subsume_array_ptr_sized_array {A : Type} (M : LiModal GF) (β : OwnState) (l p : loc) (ly : layout)
    (idx : Int) (len : Nat) (alen : A → Nat) (lst : A → List (RefinedType GF)) (T : A → IProp GF) :
    subsume ((array_ptr ly p idx len).ty_own β l) M (fun x => (sized_array ly (lst x) (alen x)).ty_own β l) T :-
      exhale ⌜layout_wf ly⌝;
      ∃ ls, exhale (sized_array ly ls len).ty_own β p;
      inhale (sized_array ly (ls.take idx.toNat) idx.toNat).ty_own β p;
      x ← ((sized_array ly (ls.drop idx.toNat) (len - idx.toNat)).ty_own β l) :‖M‖>
            (fun x => (sized_array ly (lst x) (alen x)).ty_own β l);
      return T x := by
  liFromSyntaxProof
  dsimp only [subsume,array_ptr]
  iintro ⟨%hw,%ls,H,HT⟩ ⟨%hl,_,%hi,_⟩
  ihave %hlen := sized_array_length ly ls len β p $$ H
  ihave ⟨H2,H1⟩ := split_sized_array β p ly ls len idx.toNat hw (by omega) $$ H
  have he : (idx.toNat : Int) = idx := Int.toNat_of_nonneg hi.1
  isimp only [he,← hl] at H2
  iapply HT $$ H1 H2
/-- array.v:892–893, `[instance subsume_array_ptr_sized_array]` at `| 10`. -/
@[reducible] def subsume_array_ptr_sized_array_inst := [instance subsume_array_ptr_sized_array]
attribute [instance 1001 - 10, li_instance] subsume_array_ptr_sized_array_inst
end RefinedC.Typing
