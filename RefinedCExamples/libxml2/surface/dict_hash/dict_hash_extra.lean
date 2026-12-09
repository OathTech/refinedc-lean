import RefinedC.Typing

/-!
Port of RefinedCLibxml2/dict/proofs/dict/dict_extra.v at c6abac5d:
the unsigned application rule and the CombineHash / xoroshiro64ss definitions.
The source application extension is BSD-3-Clause (project LICENSE); its Caesium
and RefinedC dependencies retain their own licences. Integer operations use
the port's Z dictionary, including floor modulus and signed shift counts.
The four u32 registrations shadow upstream's nonwrapping rules locally in
every importing source, exactly as the Coq side file does.
-/
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
namespace RefinedCExamples.libxml2.surface.dict_hash.dict_hash_extra

def uint_arith_domain (it : int_type) (n1 n2 : Int) : bin_op → Prop
  | DivOp | ModOp => n2 ≠ 0
  | ShlOp | ShrOp => 0 ≤ n1 ∧ 0 ≤ n2 ∧ n2 < bits_per_int it
  | _ => True

def uint_result (it : int_type) (nr result : Int) : Prop := result = Z.modulo nr (int_modulus it)
hint_opaque uint_result : typeclass_instances

section unsigned_arithmetic
variable {GF : BundledGFunctors} [TypeG GF]

theorem wp_uint_arith (Φ : val → IProp GF) (op : bin_op) (v1 v2 : val)
    (n1 n2 nr : Int) (it : int_type) (hu : it_signed it = false)
    (h1 : val_to_Z v1 it = some n1) (h2 : val_to_Z v2 it = some n2)
    (hop : int_arithop_result it n1 n2 op = some nr)
    (hd : uint_arith_domain it n1 n2 op) :
    (∀ v, ⌜val_of_Z (Z.modulo nr (int_modulus it)) it none = some v⌝ -∗ ▷ Φ v) ⊢
      WP (to_rtexpr (BinOp op (IntOp it) (IntOp it) (Val v1) (Val v2))) {{ Φ }} := by
  obtain ⟨v, hv⟩ := val_of_Z_is_Some none it _ (int_modulus_mod_in_range nr it hu)
  have heval : ∀ σ w, eval_bin_op op (IntOp it) (IntOp it) σ v1 v2 w ↔ w = v := by
    intro σ w
    constructor
    · intro he
      cases he with
      | RelOpII _ _ _ _ _ _ _ _ _ _ hm _ _ _ =>
        cases op <;> simp_all only [int_arithop_result, reduceCtorEq]
      | ArithOpII _ _ _ _ n1' n2' _ n' _ hg h1' h2' hw =>
        have he1 := Option.some.inj (h1'.symm.trans h1)
        have he2 := Option.some.inj (h2'.symm.trans h2)
        subst n1' n2'
        have hn : n' = nr := by
          cases op <;> simp_all [int_arithop_result, uint_arith_domain]
        subst n'
        rw [hu] at hw
        simp only [Bool.false_eq_true, ↓reduceIte] at hw
        exact Option.some.inj (hw.symm.trans hv)
      | CommaOp => cases hop
    · intro hw
      subst w
      apply ArithOpII op v1 v2 σ n1 n2 it nr v
      · cases op <;> simp_all [int_arithop_result, uint_arith_domain]
        -- Policy A1: unsigned quotients fit; this premise was absent in upstream.
        exact ⟨Int.le_trans (min_int_le_0 it) (Int.tdiv_nonneg
          (by simpa [min_int, hu] using (val_to_Z_in_range _ _ _ h1).1)
          (by simpa [min_int, hu] using (val_to_Z_in_range _ _ _ h2).1)),
          Int.le_trans (Int.tdiv_le_self _
            (by simpa [min_int, hu] using (val_to_Z_in_range _ _ _ h1).1))
            (val_to_Z_in_range _ _ _ h1).2⟩
      · exact h1
      · exact h2
      · rw [hu]
        simpa using hv
  iintro H
  iapply wp_binop_det_pure v v1 v2 Φ op ⊤ (IntOp it) (IntOp it) heval
  iapply H $$ %v %hv

theorem type_uint_arith (n1 n2 nr : Int) (op : bin_op) (it : int_type) (v1 v2 : val)
    (hop : int_arithop_result it n1 n2 op = some nr)
    [hs : TCFastDone (it_signed it = false)] (T : val → RefinedType GF → IProp GF) :
    (⌜n1 ∈ it⌝ -∗ ⌜n2 ∈ it⌝ -∗ ⌜uint_arith_domain it n1 n2 op⌝ ∗
      ∀ result : Int, ⌜uint_result it nr result⌝ -∗ T (i2v result it) (result @@ int it)) ⊢
    typed_bin_op v1 (v1 ◁ᵥ n1 @@ int it) v2 (v2 ◁ᵥ n2 @@ int it)
      op (IntOp it) (IntOp it) T := by
  unfold typed_bin_op typed_val_expr
  dsimp only [with_refinement_mk, int, int_inner_type]
  iintro HT %hv1 %hv2 %Φ HΦ
  icases HT $$ %(val_to_Z_in_range v1 it n1 hv1) %(val_to_Z_in_range v2 it n2 hv2) with ⟨%hd, HT⟩
  iapply wp_uint_arith Φ op v1 v2 n1 n2 nr it hs.tc_fast_done hv1 hv2 hop hd
  iintro %v %hv !>
  ihave HT := HT $$ %(Z.modulo nr (int_modulus it)) %(rfl : uint_result it nr (Z.modulo nr (int_modulus it)))
  isimp only [i2v, hv, Option.getD_some] at HT
  iapply HΦ $$ [ ] HT
  exact pure_intro (val_to_of_Z _ _ _ _ hv)

@[reducible] def uint32_add_inst (n1 n2 : Int) := [instance type_uint_arith (GF := GF) (hs := ⟨rfl⟩) n1 n2 (n1+n2) AddOp u32]
@[reducible] def uint32_sub_inst (n1 n2 : Int) := [instance type_uint_arith (GF := GF) (hs := ⟨rfl⟩) n1 n2 (n1-n2) SubOp u32]
@[reducible] def uint32_mul_inst (n1 n2 : Int) := [instance type_uint_arith (GF := GF) (hs := ⟨rfl⟩) n1 n2 (n1*n2) MulOp u32]
@[reducible] def uint32_shl_inst (n1 n2 : Int) := [instance type_uint_arith (GF := GF) (hs := ⟨rfl⟩) n1 n2 (n1 ≪ n2) ShlOp u32]
-- Coq's HintDb prints cost 0 for each: the fixed u32 premise is discharged
-- by Coq's instance elaborator. Supply that proof explicitly in the Lean
-- application so it does not remain an extra class premise.
attribute [instance 1001 - 0, li_instance] uint32_add_inst uint32_sub_inst uint32_mul_inst uint32_shl_inst
end unsigned_arithmetic

def dictRol31 (b : Int) := Z.lor (Z.modulo (b * 2^5) (2^32)) (Z.land b 2147483647 ≫ 26)
def dictCombineHash (a b : Int) :=
  Z.lor (Z.land (Z.modulo (Z.lxor a b + dictRol31 b) (2^32)) 4294967295) 2147483648

theorem dict_combine_result (a b : Int) :
    Z.lor (Z.land (Z.modulo (Z.lxor a b +
      Z.lor (Z.modulo (b ≪ 5) (int_modulus u32)) (Z.land b 2147483647 ≫ (31-5)))
      (int_modulus u32)) 4294967295) 2147483648 = dictCombineHash a b := by
  unfold dictCombineHash dictRol31
  rw [Z.shiftl_eq_mul_pow b 5 (by decide)]
  rfl

def hashWrap (x : Int) := Z.modulo x (2^32)
def hashRol (x n : Int) := Z.lor (hashWrap (x ≪ n)) (Z.land x 4294967295 ≫ (32-n))
def hashRor (x n : Int) := Z.lor (Z.land x 4294967295 ≫ n) (hashWrap (x ≪ (32-n)))
def hashInit (seed : Int) := (Z.lxor seed 15104, hashRol seed 15)
def hashStep (h : Int × Int) (ch : Int) :=
  let h1 := hashWrap (h.1 + ch)
  let h1 := hashWrap (h1 + hashWrap (h1 ≪ 3))
  let h2 := hashWrap (h.2 + h1)
  let h2 := hashRol h2 7
  let h2 := hashWrap (h2 + hashWrap (h2 ≪ 2))
  (h1, h2)
def hashFinish (h : Int × Int) :=
  let h1 := Z.lxor h.1 h.2
  let h1 := hashWrap (h1 + hashRol h.2 14)
  let h2 := Z.lxor h.2 h1
  let h2 := hashWrap (h2 + hashRor h1 6)
  let h1 := Z.lxor h1 h2
  let h1 := hashWrap (h1 + hashRol h2 5)
  let h2 := Z.lxor h2 h1
  let h2 := hashWrap (h2 + hashRor h1 8)
  Z.land h2 4294967295
def hashBytes (bytes : List Int) := bytes ++ [0]
theorem hashBytes_unfold (bytes : List Int) : hashBytes bytes = bytes ++ [0] := rfl
-- dict_extra.v:143: Global Opaque, after its unfolding lemma.
attribute [irreducible] hashBytes
def hashPrefix (seed : Int) (bytes : List Int) (n : Nat) := (bytes.take n).foldl hashStep (hashInit seed)
def dictHashName (seed : Int) (bytes : List Int) (maxLen : Nat) :=
  Z.lor (hashFinish (hashPrefix seed bytes (min bytes.length maxLen))) 2147483648
def hashInput (bytes : List Int) (terminated : Bool) := if terminated then hashBytes bytes else bytes

theorem hashPrefix_succ (seed : Int) (bytes : List Int) (i : Nat) (ch : Int)
    (h : bytes[i]? = some ch) : hashPrefix seed bytes (i+1) = hashStep (hashPrefix seed bytes i) ch := by
  simp only [hashPrefix, List.take_add_one, h, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem hashBytes_length (bytes : List Int) : (hashBytes bytes).length = bytes.length + 1 := by
  simp only [hashBytes_unfold, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
theorem hash_byte_nonzero (bytes : List Int) (i : Nat) (ch : Int)
    (hi : i ≤ bytes.length) (hch : (bytes ++ [0])[i]? = some ch) (hnz : ch ≠ 0) :
    i < bytes.length ∧ bytes[i]? = some ch := by
  by_cases hlt : i < bytes.length
  · exact ⟨hlt, (List.getElem?_append_left hlt).symm.trans hch⟩
  · have heq : i = bytes.length := by omega
    subst i
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hch
    exact False.elim (hnz hch.symm)
theorem hash_byte_zero (bytes : List Int) (i : Nat) (hall : Forall (fun x : Int => x ≠ 0) bytes)
    (hi : i ≤ bytes.length) (hz : (bytes ++ [0])[i]? = some 0) : i = bytes.length := by
  by_cases hlt : i < bytes.length
  · have h := (List.getElem?_append_left hlt).symm.trans hz
    exact False.elim (hall 0 (List.mem_of_getElem? h) rfl)
  · omega
theorem hashInput_readable (bytes : List Int) (terminated : Bool) (maxLen : Int) (i : Nat)
    (h : terminated = true ∨ maxLen ≤ (bytes.length : Int)) (hi : i ≤ bytes.length)
    (hmax : (i : Int) < maxLen) : i < (hashInput bytes terminated).length := by
  cases terminated
  · simp only [Bool.false_eq_true, false_or] at h
    simp only [hashInput, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [hashInput, ↓reduceIte, hashBytes_length]
    omega
theorem hashInput_nonzero (bytes : List Int) (terminated : Bool) (i : Nat) (ch : Int)
    (hi : i ≤ bytes.length) (h : (hashInput bytes terminated)[i]? = some ch) (hnz : ch ≠ 0) :
    i < bytes.length ∧ bytes[i]? = some ch := by
  cases terminated
  · simp only [hashInput, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨(List.getElem?_eq_some_iff.mp h).1, h⟩
  · simp only [hashInput, ↓reduceIte, hashBytes_unfold] at h
    exact hash_byte_nonzero bytes i ch hi h hnz
theorem hashInput_zero (bytes : List Int) (terminated : Bool) (i : Nat)
    (hall : Forall (fun x : Int => x ≠ 0) bytes) (hi : i ≤ bytes.length)
    (h : (hashInput bytes terminated)[i]? = some 0) : i = bytes.length := by
  cases terminated
  · simp only [hashInput, Bool.false_eq_true, ↓reduceIte] at h
    exact False.elim (hall 0 (List.mem_of_getElem? h) rfl)
  · simp only [hashInput, ↓reduceIte, hashBytes_unfold] at h
    exact hash_byte_zero bytes i hall hi h

-- dict_extra.v:200: Global Opaque, after the three input lemmas.
attribute [irreducible] hashInput

def rngResult (a : Int) := Z.land (hashWrap (hashRol (hashWrap (a * 2654435771)) 5 * 5)) 4294967295
def rngNext0 (a b : Int) := Z.lxor (Z.lxor (hashRol a 26) (Z.lxor b a)) (hashWrap (Z.lxor b a ≪ 9))
def rngNext1 (a b : Int) := hashRol (Z.lxor b a) 13

open Lean Elab Tactic in
elab "dict_combine_pure" : tactic => withoutRecover do
  liUnfoldInAll #[``uint_result]
  liSubst
  evalTactic (← `(tactic| liApply dict_combine_result))

/- The application's hash_name side-condition tactic: upstream's list lemmas,
arithmetic assertions, prefix rewrite and modulo-equation rewrites. All failure
handling uses the port fronts. No counterpart or engine registration is added. -/
open Lean Meta Elab Tactic

private def hashHypotheses : TacticM (Array LocalDecl) := withMainContext do
  return (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail) |>.reverse

-- hash_name's first arm: the high-bit uint_result equation.
private def hashHighBit : TacticM Unit := withMainContext do
  let hs ← hashHypotheses
  liMatch (hs.map fun d => do
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``uint_result 3 do liNoMatch "hash_name: not uint_result"
    let args := ty.getAppArgs
    let shift ← Term.elabTerm (← `(term| (1 : Int) ≪ 31)) none
    unless ← isDefEq args[0]! (mkConst ``u32) do liNoMatch "hash_name: not u32"
    unless ← isDefEq args[1]! shift do liNoMatch "hash_name: not the high bit"
    let g ← getMainGoal
    let g ← liChangeLocalDecl g d.fvarId (← mkEq args[2]! (mkIntLit 2147483648))
    replaceMainGoal [g]
    liRewrite (.setoidGoal (mkFVar d.fvarId) false)
    liReflexivity)

private def hashPose (c : Name) (args : Array Expr) : TacticM FVarId := withMainContext do
  let g ← getMainGoal
  let e := mkAppN (← mkConstWithFreshMVarLevels c) args
  let (ms, _, concl) ← forallMetaTelescope (← inferType e)
  for m in ms do
    m.mvarId!.setKind .syntheticOpaque
    setGoals [m.mvarId!]
    liSolve liLia
  setGoals [g]
  let (h, g') ← (← g.assert ((← getLCtx).getUnusedName `Hhash) (← instantiateMVars concl)
    (← instantiateMVars (mkAppN e ms))).intro1P
  replaceMainGoal [g']
  return h

private def hashLookup (d : LocalDecl) (input : Bool) : TacticM (Expr × Expr × Expr × Expr) := withMainContext do
  let bytes ← mkFreshExprMVar (mkApp (mkConst ``List [0]) (mkConst ``Int))
  let term ← mkFreshExprMVar (mkConst ``Bool)
  let i ← mkFreshExprMVar (mkConst ``Nat)
  let ch ← mkFreshExprMVar (mkConst ``Int)
  let src ← if input then mkAppM ``hashInput #[bytes,term] else pure bytes
  let pat ← mkEq (← mkAppM ``GetElem?.getElem? #[src,i]) (← mkAppM ``Option.some #[ch])
  unless ← isDefEq d.type pat do liNoMatch "hash_name: not the selected lookup"
  return (← instantiateMVars bytes, ← instantiateMVars term, ← instantiateMVars i, ← instantiateMVars ch)

private def hashReadable : TacticM Unit := withMainContext do
  let goal ← (← getMainGoal).getType
  let lengths := liSubterms goal (fun e => e.isAppOfArity ``List.length 2 &&
    e.getAppArgs[1]!.isAppOfArity ``hashInput 2)
  let hs ← hashHypotheses
  liMatch (lengths.flatMap fun len => hs.flatMap fun readable => hs.map fun bound => do
    let args := len.getAppArgs[1]!.getAppArgs
    let bytes := args[0]!
    let term := args[1]!
    let maxLen ← mkFreshExprMVar (mkConst ``Int)
    let size ← mkAppM ``List.length #[bytes]
    let sizeZ ← mkAppM ``Int.ofNat #[size]
    let pat ← mkAppM ``Or #[← mkEq term (mkConst ``Bool.true),
      ← mkAppM ``LE.le #[maxLen,sizeZ]]
    unless ← isDefEq readable.type pat do liNoMatch "hash_name: no readability disjunction"
    let i ← mkFreshExprMVar (mkConst ``Nat)
    unless ← isDefEq bound.type (← mkAppM ``LE.le #[i,size]) do
      liNoMatch "hash_name: no matching index bound"
    discard <| hashPose ``hashInput_readable
      #[bytes,term,← instantiateMVars maxLen,← instantiateMVars i,readable.toExpr]
    liLia)

private def hashIndexBound (bytes i : Expr) : TacticM Expr := withMainContext do
  let g ← getMainGoal
  let size ← mkAppM ``List.length #[bytes]
  let p ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[i,size])
  setGoals [p.mvarId!]
  liSolve liLia
  setGoals [g]
  instantiateMVars p

-- Upstream matches explicit nonzero/Forall hypotheses. Only the index bound
-- is discharged by lia; the selected lookup and predicate proofs are passed.
private def hashUseLookup (bytes term i ch : Expr) (d : LocalDecl)
    (input nonzero : Bool) : TacticM Unit := do
  let hs ← hashHypotheses
  if nonzero then
    liMatch (hs.map fun nz => withMainContext do
      unless ← isDefEq nz.type (← mkAppM ``Ne #[ch,mkIntLit 0]) do
        liNoMatch "hash_name: no explicit nonzero hypothesis"
      let bound ← hashIndexBound bytes i
      let args := if input then #[bytes,term,i,ch,bound,d.toExpr,nz.toExpr]
        else #[bytes,i,ch,bound,d.toExpr,nz.toExpr]
      let h ← hashPose (if input then ``hashInput_nonzero else ``hash_byte_nonzero) args
      let gs ← liDestruct h .pair
      replaceMainGoal (gs.map Prod.fst)
      liClear d.fvarId)
  else
    liMatch (hs.map fun hall => withMainContext do
      unless ← isDefEq ch (mkIntLit 0) do liNoMatch "hash_name: not a zero byte"
      let pred ← Term.elabTerm (← `(term| fun x : Int => x ≠ 0)) none
      unless ← isDefEq hall.type (← mkAppM ``Forall #[pred,bytes]) do
        liNoMatch "hash_name: no explicit nonzero Forall hypothesis"
      let bound ← hashIndexBound bytes i
      let args := if input then #[bytes,term,i,hall.toExpr,bound,d.toExpr]
        else #[bytes,i,hall.toExpr,bound,d.toExpr]
      discard <| hashPose (if input then ``hashInput_zero else ``hash_byte_zero) args
      liClear d.fvarId)

private def hashReadValue : TacticM Unit := withMainContext do
  let hs ← hashHypotheses
  -- Upstream searches every nonzero match before trying the zero clause.
  liMatch (#[true, false].flatMap fun nonzero => hs.map fun d => do
    let (bytes,term,i,ch) ← hashLookup d true
    hashUseLookup bytes term i ch d true nonzero)

private def hashUnfoldBytes : TacticM Unit := withMainContext do
  let hs ← hashHypotheses
  liMatch (hs.flatMap fun d =>
    (liSubterms d.type (·.isAppOfArity ``hashBytes 1)).map fun _ => do
      let proof := mkConst ``hashBytes_unfold
      liRewrite (.setoidInHyp proof d.fvarId false))

private def hashReadTerminatedByte : TacticM Unit := withMainContext do
  let hs ← hashHypotheses
  liMatch (#[true, false].flatMap fun nonzero => hs.map fun d => do
    let bytes ← mkFreshExprMVar (mkApp (mkConst ``List [0]) (mkConst ``Int))
    let i ← mkFreshExprMVar (mkConst ``Nat)
    let ch ← mkFreshExprMVar (mkConst ``Int)
    let tail ← mkListLit (mkConst ``Int) [mkIntLit 0]
    let src ← mkAppM ``List.append #[bytes,tail]
    let pat ← mkEq (← mkAppM ``GetElem?.getElem? #[src,i]) (← mkAppM ``Option.some #[ch])
    unless ← isDefEq d.type pat do liNoMatch "hash_name: not the terminated-list lookup"
    let bytes ← instantiateMVars bytes
    let i ← instantiateMVars i
    let ch ← instantiateMVars ch
    hashUseLookup bytes (mkConst ``Bool.true) i ch d false nonzero)

private def hashPrefixRewrite : TacticM Unit := withMainContext do
  let goal ← (← getMainGoal).getType
  let prefixes := liSubterms goal (·.isAppOfArity ``hashPrefix 3)
  let hs ← hashHypotheses
  liMatch (prefixes.flatMap fun pre => hs.map fun d => do
    let (bytes,_,i,ch) ← hashLookup d false
    let args := pre.getAppArgs
    unless ← isDefEq args[1]! bytes do liNoMatch "hash_name: other byte list"
    unless ← isDefEq args[2]! (← mkAppM ``Nat.succ #[i]) do
      liNoMatch "hash_name: not the successor prefix"
    let proof := mkAppN (mkConst ``hashPrefix_succ) #[args[0]!,bytes,i,ch,d.toExpr]
    liRewrite (.setoidGoal proof false))

private def hashMinRewrite : TacticM Unit := withMainContext do
  let goal ← (← getMainGoal).getType
  -- Elaboration of `min` in a Lean annotation can leave the class projection
  -- `Min.min` applied to Nat, definitionally upstream's `Nat.min`.
  let mins := liSubterms goal (fun e =>
    (e.isAppOfArity ``Nat.min 2 || e.isAppOfArity ``Min.min 4) &&
    e.appFn!.appArg!.isAppOfArity ``List.length 2)
  let mins ← mins.filterM fun e =>
    isDefEq e (mkApp2 (mkConst ``Nat.min) e.appFn!.appArg! e.appArg!)
  let hs ← hashHypotheses
  liMatch (mins.flatMap fun mn => hs.map fun d => do
    let i ← mkFreshExprMVar (mkConst ``Nat)
    unless ← isDefEq d.type (← mkAppM ``LE.le #[i,mn.appFn!.appArg!]) do
      liNoMatch "hash_name: no matching index bound"
    let g ← getMainGoal
    let eq ← mkEq (← instantiateMVars i) mn
    let p ← mkFreshExprSyntheticOpaqueMVar eq
    setGoals [p.mvarId!]
    liSolve liLia
    setGoals [g]
    let (h, g') ← (← g.assert ((← getLCtx).getUnusedName `Heq)
      eq (← instantiateMVars p)).intro1P
    replaceMainGoal [g']
    withMainContext do
      let proof ← mkAppM ``Eq.symm #[mkFVar h]
      liRewrite (.setoidGoal proof false))

private def hashModuloRewrite : TacticM Unit := withMainContext do
  let hs ← hashHypotheses
  liMatch (hs.map fun d => do
    unless d.type.isAppOfArity ``Eq 3 do liNoMatch "hash_name: not an equation"
    let rhs := d.type.getAppArgs[2]!
    unless rhs.isAppOfArity ``Z.modulo 2 do liNoMatch "hash_name: not a modulo result"
    let modulus ← mkAppM ``int_modulus #[mkConst ``u32]
    unless ← isDefEq rhs.getAppArgs[1]! modulus do liNoMatch "hash_name: not the u32 modulus"
    liProgress (liRewrite (.setoidGoal (← mkAppM ``Eq.symm #[d.toExpr]) false)))

elab "hash_name" : tactic => withoutRecover do
  liTry hashHighBit
  -- Nat.add_1_r is definitional in Lean; no extra rewrite lemma is introduced.
  liAllGoals <| liTry liReflexivity
  liAllGoals <| liTry do
    liRewrite (.setoidGoal (mkConst ``hashBytes_length) false)
    liLia
  liAllGoals <| liTry hashReadable
  liAllGoals <| liRepeat hashReadValue
  liAllGoals <| liRepeat hashUnfoldBytes
  liAllGoals <| liRepeat hashReadTerminatedByte
  liAllGoals <| liTry liLia
  liAllGoals <| liTry hashPrefixRewrite
  liAllGoals <| liTry hashMinRewrite
  liAllGoals <| liUnfoldInAll #[``uint_result]
  liAllGoals <| liUnfoldInAll #[``dictHashName, ``hashStep, ``hashFinish, ``hashRol, ``hashRor, ``hashWrap] false
  liAllGoals <| liRepeat hashModuloRewrite
  liAllGoals liReflexivity

end RefinedCExamples.libxml2.surface.dict_hash.dict_hash_extra
