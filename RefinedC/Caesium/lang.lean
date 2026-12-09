/-
RefinedC/Caesium/lang.lean — the transcription of RefinedC `theories/caesium/lang.v` (upstream at 2e89846b, BSD:
docs/licenses/RefinedC-BSD.txt); each item's status is recorded in
RefinedC/Caesium/CORRESPONDENCE.md.

The Iris language instance of `lang.v:714–720` (`c_lang_mixin`, `c_ectxi_lang`, `c_ectx_lang`, `c_lang`) and the `leibnizO`
canonical structures of `lang.v:735–742` are the recorded SPLIT to `RefinedC/Iris/`: this module is Iris-free.
-/
import RefinedC.Caesium.base
import RefinedC.Caesium.byte
import RefinedC.Caesium.layout
import RefinedC.Caesium.int_type
import RefinedC.Caesium.loc
import RefinedC.Caesium.val
import RefinedC.Caesium.heap
import RefinedC.Caesium.struct
set_option autoImplicit false

namespace RefinedC.Caesium

/-! * Definition of the language -/

abbrev label := String

-- see http://compcert.inria.fr/doc/html/compcert.cfrontend.Cop.html#binary_operation
inductive bin_op : Type
  | AddOp | SubOp | MulOp | DivOp | ModOp | AndOp | OrOp | XorOp | ShlOp
  | ShrOp | EqOp (rit : int_type) | NeOp (rit : int_type) | LtOp (rit : int_type)
  | GtOp (rit : int_type) | LeOp (rit : int_type) | GeOp (rit : int_type) | Comma
  -- Ptr is the second argument and offset the first
  | PtrOffsetOp (ly : layout) | PtrNegOffsetOp (ly : layout)
  | PtrDiffOp (ly : layout)
export bin_op (AddOp SubOp MulOp DivOp ModOp AndOp OrOp XorOp ShlOp ShrOp EqOp NeOp LtOp GtOp LeOp GeOp Comma
  PtrOffsetOp PtrNegOffsetOp PtrDiffOp)

inductive un_op : Type
  | NotBoolOp | NotIntOp | NegOp | CastOp (ot : op_type)
export un_op (NotBoolOp NotIntOp NegOp CastOp)
inductive order : Type
  | ScOrd | Na1Ord | Na2Ord
export order (ScOrd Na1Ord Na2Ord)

/-- lang.v:28: `Inductive expr`. Caesium's expressions. An operation carries the operand types (`op_type`) it is
performed at; `Deref` reads memory, `Call` calls a function value, `Val` embeds a value, and a variable (`Var`) is
replaced by the location of its stack slot when a function is called. Generated code modules write these terms
through `RefinedC.Caesium.notation`; `expr_step` gives their head steps. -/
inductive expr : Type
  | Var (x : var_name)
  | Val (v : val)
  | UnOp (op : un_op) (ot : op_type) (e : expr)
  | BinOp (op : bin_op) (ot1 ot2 : op_type) (e1 e2 : expr)
  | CopyAllocId (ot1 : op_type) (e1 : expr) (e2 : expr)
  | Deref (o : order) (ot : op_type) (memcast : Bool) (e : expr)
  | CAS (ot : op_type) (e1 e2 e3 : expr)
  | Call (f : expr) (args : List expr)
  | Concat (es : List expr)
  | IfE (ot : op_type) (e1 e2 e3 : expr)
  | Alloc (ly : layout) (e : expr)
  | SkipE (e : expr)
  | StuckE -- stuck expression
export expr (Var Val UnOp BinOp CopyAllocId Deref CAS Call Concat IfE Alloc SkipE StuckE)

theorem expr_ind (P : expr → Prop) :
    (∀ (x : var_name), P (Var x)) →
    (∀ (v : val), P (Val v)) →
    (∀ (op : un_op) (ot : op_type) (e : expr), P e → P (UnOp op ot e)) →
    (∀ (op : bin_op) (ot1 ot2 : op_type) (e1 e2 : expr), P e1 → P e2 → P (BinOp op ot1 ot2 e1 e2)) →
    (∀ (ot1 : op_type) (e1 e2 : expr), P e1 → P e2 → P (CopyAllocId ot1 e1 e2)) →
    (∀ (o : order) (ot : op_type) (memcast : Bool) (e : expr), P e → P (Deref o ot memcast e)) →
    (∀ (ot : op_type) (e1 e2 e3 : expr), P e1 → P e2 → P e3 → P (CAS ot e1 e2 e3)) →
    (∀ (f : expr) (args : List expr), P f → Forall P args → P (Call f args)) →
    (∀ (es : List expr), Forall P es → P (Concat es)) →
    (∀ (ot : op_type) (e1 e2 e3 : expr), P e1 → P e2 → P e3 → P (IfE ot e1 e2 e3)) →
    (∀ (ly : layout) (e : expr), P e → P (Alloc ly e)) →
    (∀ (e : expr), P e → P (SkipE e)) →
    (P StuckE) →
    ∀ (e : expr), P e :=
  fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 e =>
    expr.rec (motive_1 := P) (motive_2 := Forall P) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      (List.forall_mem_nil P) (fun _ _ hx hl => List.forall_mem_cons.mpr ⟨hx, hl⟩) e

theorem val_inj : Function.Injective Val := fun _ _ h => expr.Val.inj h

/-- lang.v:74: `Inductive stmt`. Caesium's statements: a function body is a map from labels to statements
(`function.f_code`), each a sequence of assignments, expression statements and frees that ends in a `Goto`, a
`Return`, a conditional or a `Switch`. `stmt_step` gives their head steps. Upstream's note: there is no explicit
Fork. Instead the initial state can contain multiple threads (like a processor which has a fixed number of hardware
threads). -/
inductive stmt : Type
  | Goto (b : label)
  | Return (e : expr)
  -- join : label of the join point, only for informational purposes
  | IfS (ot : op_type) (join : Option label) (e : expr) (s1 s2 : stmt)
  -- m: map from values of e to indices into bs, def: default
  | Switch (it : int_type) (e : expr) (m : gmap Int Nat) (bs : List stmt) («def» : stmt)
  | Assign (o : order) (ot : op_type) (e1 e2 : expr) (s : stmt)
  | Free (ly : layout) (e : expr) (s : stmt)
  | SkipS (s : stmt)
  | StuckS -- stuck statement
  | ExprS (e : expr) (s : stmt)
export stmt (Goto Return IfS Switch Assign Free SkipS StuckS ExprS)

/-- lang.v:90: `Record function`. A function: its parameters and its local variables, each with the layout of its
stack slot, its basic blocks by label (`f_code`) and the label of its entry block (`f_init`). A generated code module
defines one per C function (`impl_<name>`); `RefinedC.Typing.typed_function` states that one meets a specification. -/
structure function where
  f_args : List (var_name × layout)
  f_local_vars : List (var_name × layout)
  -- TODO should we add this: f_ret : layout; ?
  f_code : gmap label stmt
  f_init : label
export function (f_args f_local_vars f_code f_init)

-- TODO: put both function and bytes in the same heap or make pointers disjoint
/-- lang.v:99: `Record state`. The machine state: the heap with its allocations (`st_heap`) and the function table
(`st_fntbl`), which maps an address to the function a call of that address runs. -/
structure state where
  st_heap : heap_state
  st_fntbl : gmap addr function
export state (st_heap st_fntbl)

def heap_fmap (f : heap → heap) (σ : state) : state := {
  st_heap := { hs_heap := f σ.st_heap.hs_heap, hs_allocs := σ.st_heap.hs_allocs },
  st_fntbl := σ.st_fntbl
}

structure runtime_function where
  -- locations of args and local vars are substitued in the body
  rf_fn : function
  -- locations in the stack frame (locations of arguments and local
  -- vars allocated on Call, need to be freed by Return)
  rf_locs : List (loc × layout)
export runtime_function (rf_fn rf_locs)

mutual
inductive runtime_expr : Type
  | Expr (e : rtexpr)
  | Stmt (rf : runtime_function) (s : rtstmt)
  | AllocFailed
inductive rtexpr : Type
  | RTVar (x : var_name)
  | RTVal (v : val)
  | RTUnOp (op : un_op) (ot : op_type) (e : runtime_expr)
  | RTBinOp (op : bin_op) (ot1 ot2 : op_type) (e1 e2 : runtime_expr)
  | RTCopyAllocId (ot1 : op_type) (e1 : runtime_expr) (e2 : runtime_expr)
  | RTDeref (o : order) (ot : op_type) (memcast : Bool) (e : runtime_expr)
  | RTCall (f : runtime_expr) (args : List runtime_expr)
  | RTCAS (ot : op_type) (e1 e2 e3 : runtime_expr)
  | RTConcat (es : List runtime_expr)
  | RTAlloc (ly : layout) (e : runtime_expr)
  | RTIfE (ot : op_type) (e1 e2 e3 : runtime_expr)
  | RTSkipE (e : runtime_expr)
  | RTStuckE
inductive rtstmt : Type
  | RTGoto (b : label)
  | RTReturn (e : runtime_expr)
  | RTIfS (ot : op_type) (join : Option label) (e : runtime_expr) (s1 s2 : stmt)
  | RTSwitch (it : int_type) (e : runtime_expr) (m : gmap Int Nat) (bs : List stmt) («def» : stmt)
  | RTAssign (o : order) (ot : op_type) (e1 e2 : runtime_expr) (s : stmt)
  | RTFree (ly : layout) (e : runtime_expr) (s : stmt)
  | RTSkipS (s : stmt)
  | RTStuckS
  | RTExprS (e : runtime_expr) (s : stmt)
end
export runtime_expr (Expr Stmt AllocFailed)
export rtexpr (RTVar RTVal RTUnOp RTBinOp RTCopyAllocId RTDeref RTCall RTCAS RTConcat RTAlloc RTIfE RTSkipE RTStuckE)
export rtstmt (RTGoto RTReturn RTIfS RTSwitch RTAssign RTFree RTSkipS RTStuckS RTExprS)

/-! Proof tooling (not an item): the mutual inductive's `injEq` lemmas are reserved names realised on demand; Lean does not
realise them through the `export` aliases, so they are registered here under their full names. -/
attribute [local simp] runtime_expr.Expr.injEq runtime_expr.Stmt.injEq rtexpr.RTVar.injEq rtexpr.RTVal.injEq rtexpr.RTUnOp.injEq rtexpr.RTBinOp.injEq rtexpr.RTCopyAllocId.injEq rtexpr.RTDeref.injEq rtexpr.RTCall.injEq rtexpr.RTCAS.injEq rtexpr.RTConcat.injEq rtexpr.RTAlloc.injEq rtexpr.RTIfE.injEq rtexpr.RTSkipE.injEq rtstmt.RTGoto.injEq rtstmt.RTReturn.injEq rtstmt.RTIfS.injEq rtstmt.RTSwitch.injEq rtstmt.RTAssign.injEq rtstmt.RTFree.injEq rtstmt.RTSkipS.injEq rtstmt.RTExprS.injEq

def to_rtexpr (e : expr) : runtime_expr :=
  Expr <| match e with
  | Var x => RTVar x
  | Val v => RTVal v
  | UnOp op ot e => RTUnOp op ot (to_rtexpr e)
  | BinOp op ot1 ot2 e1 e2 => RTBinOp op ot1 ot2 (to_rtexpr e1) (to_rtexpr e2)
  | CopyAllocId ot1 e1 e2 => RTCopyAllocId ot1 (to_rtexpr e1) (to_rtexpr e2)
  | Deref o ot mc e => RTDeref o ot mc (to_rtexpr e)
  | Call f args => RTCall (to_rtexpr f) (List.map to_rtexpr args)
  | CAS ot e1 e2 e3 => RTCAS ot (to_rtexpr e1) (to_rtexpr e2) (to_rtexpr e3)
  | Concat es => RTConcat (List.map to_rtexpr es)
  | IfE ot e1 e2 e3 => RTIfE ot (to_rtexpr e1) (to_rtexpr e2) (to_rtexpr e3)
  | Alloc ly e => RTAlloc ly (to_rtexpr e)
  | SkipE e => RTSkipE (to_rtexpr e)
  | StuckE => RTStuckE
def coerce_rtexpr := to_rtexpr
/-- `Coercion coerce_rtexpr : expr >-> runtime_expr`. -/
instance : Coe expr runtime_expr := ⟨coerce_rtexpr⟩
def to_rtstmt (rf : runtime_function) (s : stmt) : runtime_expr :=
  Stmt rf <| match s with
  | Goto b => RTGoto b
  | Return e => RTReturn (to_rtexpr e)
  | IfS ot join e s1 s2 => RTIfS ot join (to_rtexpr e) s1 s2
  | Switch it e m bs «def» => RTSwitch it (to_rtexpr e) m bs «def»
  | Assign o ot e1 e2 s => RTAssign o ot (to_rtexpr e1) (to_rtexpr e2) s
  | Free ly e s => RTFree ly (to_rtexpr e) s
  | SkipS s => RTSkipS s
  | StuckS => RTStuckS
  | ExprS e s => RTExprS (to_rtexpr e) s

/-- Proof tooling (not an item): `List.map to_rtexpr` is injective on a list whose elements `to_rtexpr` is injective on. -/
private theorem map_to_rtexpr_inj (l1 : List expr) :
    Forall (fun e1 => ∀ e2, to_rtexpr e1 = to_rtexpr e2 → e1 = e2) l1 →
    ∀ l2, List.map to_rtexpr l1 = List.map to_rtexpr l2 → l1 = l2 := by
  induction l1 with
  | nil => intro _ l2 h; cases l2 <;> simp_all
  | cons x l ih =>
    intro hall l2 h
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.mp hall
    cases l2 with
    | nil => simp at h
    | cons y l2 => simp only [List.map, List.cons.injEq] at h; rw [hx y h.1, ih hl l2 h.2]

/-- Proof tooling (not an item): the simp set that unfolds one `to_rtexpr` and splits the constructor equality. -/
local macro "rt_simp" h:ident : tactic => `(tactic| simp only [to_rtexpr, runtime_expr.Expr.injEq, rtexpr.RTVar.injEq,
  rtexpr.RTVal.injEq, rtexpr.RTUnOp.injEq, rtexpr.RTBinOp.injEq, rtexpr.RTCopyAllocId.injEq, rtexpr.RTDeref.injEq,
  rtexpr.RTCall.injEq, rtexpr.RTCAS.injEq, rtexpr.RTConcat.injEq, rtexpr.RTIfE.injEq, rtexpr.RTAlloc.injEq,
  rtexpr.RTSkipE.injEq, reduceCtorEq] at $h:ident)

theorem to_rtexpr_inj : Function.Injective to_rtexpr := by
  intro e1
  refine expr_ind (fun e1 => ∀ e2, to_rtexpr e1 = to_rtexpr e2 → e1 = e2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e1
  · intro x e2 h; cases e2 <;> rt_simp h; rw [h]
  · intro v e2 h; cases e2 <;> rt_simp h; rw [h]
  · intro op ot e ih e2 h; cases e2 <;> rt_simp h; obtain ⟨rfl, rfl, h⟩ := h; rw [ih _ h]
  · intro op ot1 ot2 e1 e2 ih1 ih2 e' h; cases e' <;> rt_simp h; obtain ⟨rfl, rfl, rfl, h1, h2⟩ := h; rw [ih1 _ h1, ih2 _ h2]
  · intro ot1 e1 e2 ih1 ih2 e' h; cases e' <;> rt_simp h; obtain ⟨rfl, h1, h2⟩ := h; rw [ih1 _ h1, ih2 _ h2]
  · intro o ot mc e ih e2 h; cases e2 <;> rt_simp h; obtain ⟨rfl, rfl, rfl, h⟩ := h; rw [ih _ h]
  · intro ot e1 e2 e3 ih1 ih2 ih3 e' h; cases e' <;> rt_simp h; obtain ⟨rfl, h1, h2, h3⟩ := h; rw [ih1 _ h1, ih2 _ h2, ih3 _ h3]
  · intro f args ihf ihargs e' h; cases e' <;> rt_simp h; rw [ihf _ h.1, map_to_rtexpr_inj args ihargs _ h.2]
  · intro es ihes e' h; cases e' <;> rt_simp h; rw [map_to_rtexpr_inj es ihes _ h]
  · intro ot e1 e2 e3 ih1 ih2 ih3 e' h; cases e' <;> rt_simp h; obtain ⟨rfl, h1, h2, h3⟩ := h; rw [ih1 _ h1, ih2 _ h2, ih3 _ h3]
  · intro ly e ih e2 h; cases e2 <;> rt_simp h; obtain ⟨rfl, h⟩ := h; rw [ih _ h]
  · intro e ih e2 h; cases e2 <;> rt_simp h; rw [ih _ h]
  · intro e2 h; cases e2 <;> rt_simp h; rfl
/-- Proof tooling (not an item): `to_rtexpr_inj` as a rewrite. -/
private theorem to_rtexpr_eq_iff (e1 e2 : expr) : to_rtexpr e1 = to_rtexpr e2 ↔ e1 = e2 :=
  ⟨fun h => to_rtexpr_inj h, fun h => h ▸ rfl⟩
instance to_rtstmt_inj : Inj2 (· = ·) (· = ·) (· = ·) to_rtstmt where
  inj2 rf1 s1 rf2 s2 h := by
    simp only [to_rtstmt, runtime_expr.Stmt.injEq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨rfl, ?_⟩
    cases s1 <;> cases s2 <;> simp only [rtstmt.RTGoto.injEq, rtstmt.RTReturn.injEq, rtstmt.RTIfS.injEq, rtstmt.RTSwitch.injEq, rtstmt.RTAssign.injEq,
      rtstmt.RTFree.injEq, rtstmt.RTSkipS.injEq, rtstmt.RTExprS.injEq, reduceCtorEq, to_rtexpr_eq_iff] at h
    all_goals first
      | rfl
      | (simp only [stmt.Goto.injEq, stmt.Return.injEq, stmt.IfS.injEq, stmt.Switch.injEq, stmt.Assign.injEq, stmt.Free.injEq, stmt.SkipS.injEq, stmt.ExprS.injEq]; exact h)

/-! *** Substitution -/
def subst (x : var_name) (v : val) (e : expr) : expr :=
  match e with
  | Var y => if decide (x = y) then Val v else Var y
  | Val v => Val v
  | UnOp op ot e => UnOp op ot (subst x v e)
  | BinOp op ot1 ot2 e1 e2 => BinOp op ot1 ot2 (subst x v e1) (subst x v e2)
  | CopyAllocId ot1 e1 e2 => CopyAllocId ot1 (subst x v e1) (subst x v e2)
  | Deref o ot mc e => Deref o ot mc (subst x v e)
  | Call e es => Call (subst x v e) (List.map (subst x v) es)
  | CAS ly e1 e2 e3 => CAS ly (subst x v e1) (subst x v e2) (subst x v e3)
  | Concat el => Concat (List.map (subst x v) el)
  | IfE ot e1 e2 e3 => IfE ot (subst x v e1) (subst x v e2) (subst x v e3)
  | Alloc ly e => Alloc ly (subst x v e)
  | SkipE e => SkipE (subst x v e)
  | StuckE => StuckE

def subst_l (xs : List (var_name × val)) (e : expr) : expr :=
  match xs with
  | (x, v) :: xs' => subst_l xs' (subst x v e)
  | _ => e

def subst_stmt (xs : List (var_name × val)) (s : stmt) : stmt :=
  match s with
  | Goto b => Goto b
  | Return e => Return (subst_l xs e)
  | IfS ot join e s1 s2 => IfS ot join (subst_l xs e) (subst_stmt xs s1) (subst_stmt xs s2)
  | Switch it e m' bs «def» => Switch it (subst_l xs e) m' (List.map (subst_stmt xs) bs) (subst_stmt xs «def»)
  | Assign o ot e1 e2 s => Assign o ot (subst_l xs e1) (subst_l xs e2) (subst_stmt xs s)
  | Free ly e s => Free ly (subst_l xs e) (subst_stmt xs s)
  | SkipS s => SkipS (subst_stmt xs s)
  | StuckS => StuckS
  | ExprS e s => ExprS (subst_l xs e) (subst_stmt xs s)

def subst_function (xs : List (var_name × val)) (f : function) : function := {
  f_code := (subst_stmt xs) <$> f.f_code,
  f_args := f.f_args, f_init := f.f_init, f_local_vars := f.f_local_vars
}

/-! *** Evaluation of operations -/

/-- evaluation can be non-deterministic for comparing pointers -/
inductive eval_bin_op : bin_op → op_type → op_type → state → val → val → val → Prop
  | PtrOffsetOpIP (v1 v2 : val) (σ : state) (o : Int) (l : loc) (ly : layout) (it : int_type) :
    val_to_Z v1 it = some o →
    val_to_loc v2 = some l →
    -- TODO: should we have an alignment check here?
    heap_state_loc_in_bounds (l offset{ly}ₗ o) 0 σ.st_heap →
    eval_bin_op (PtrOffsetOp ly) (IntOp it) PtrOp σ v1 v2 (val_of_loc (l offset{ly}ₗ o))
  | PtrNegOffsetOpIP (v1 v2 : val) (σ : state) (o : Int) (l : loc) (ly : layout) (it : int_type) :
    val_to_Z v1 it = some o →
    val_to_loc v2 = some l →
    heap_state_loc_in_bounds (l offset{ly}ₗ -o) 0 σ.st_heap →
    -- TODO: should we have an alignment check here?
    eval_bin_op (PtrNegOffsetOp ly) (IntOp it) PtrOp σ v1 v2 (val_of_loc (l offset{ly}ₗ -o))
  | PtrDiffOpPP (v1 v2 : val) (σ : state) (l1 l2 : loc) (ly : layout) (v : val) :
    val_to_loc v1 = some l1 →
    val_to_loc v2 = some l2 →
    l1.1 = l2.1 →
    (0 : Int) < ly.ly_size →
    valid_ptr l1 σ.st_heap →
    valid_ptr l2 σ.st_heap →
    val_of_Z (Z.div (l1.2 - l2.2) ly.ly_size) ptrdiff_t none = some v →
    eval_bin_op (PtrDiffOp ly) PtrOp PtrOp σ v1 v2 v
  | CmpOpPP (v1 v2 : val) (σ : state) (l1 l2 : loc) (v : val) (op : bin_op) (e b : Bool) (rit : int_type) :
    val_to_loc v1 = some l1 →
    val_to_loc v2 = some l2 →
    heap_loc_eq l1 l2 σ.st_heap = some e →
    (match op with
    | EqOp rit => some (e, rit)
    | NeOp rit => some (!e, rit)
    | _ => none) = some (b, rit) →
    val_of_Z (bool_to_Z b) rit none = some v →
    eval_bin_op op PtrOp PtrOp σ v1 v2 v
  | RelOpPP (v1 v2 : val) (σ : state) (l1 l2 : loc) (p : Option alloc_id) (a1 a2 : addr) (v : val) (b : Bool) (op : bin_op) (rit : int_type) :
    val_to_loc v1 = some l1 →
    val_to_loc v2 = some l2 →
    -- Note that this enforces that the locations have the same provenance.
    l1 = (ProvAlloc p, a1) →
    l2 = (ProvAlloc p, a2) →
    valid_ptr l1 σ.st_heap → valid_ptr l2 σ.st_heap →
    -- Equal comparison is handled by heap_loc_eq
    (match op with
    | LtOp rit => some (decide (a1 < a2), rit)
    | GtOp rit => some (decide (a1 > a2), rit)
    | LeOp rit => some (decide (a1 ≤ a2), rit)
    | GeOp rit => some (decide (a1 ≥ a2), rit)
    | _ => none) = some (b, rit) →
    val_of_Z (bool_to_Z b) rit none = some v →
    eval_bin_op op PtrOp PtrOp σ v1 v2 v
  | RelOpII (op : bin_op) (v1 v2 v : val) (σ : state) (n1 n2 : Int) (it : int_type) (b : Bool) (rit : int_type) :
    (match op with
    | EqOp rit => some (decide (n1 = n2), rit)
    | NeOp rit => some (decide (n1 ≠ n2), rit)
    | LtOp rit => some (decide (n1 < n2), rit)
    | GtOp rit => some (decide (n1 > n2), rit)
    | LeOp rit => some (decide (n1 ≤ n2), rit)
    | GeOp rit => some (decide (n1 ≥ n2), rit)
    | _ => none) = some (b, rit) →
    val_to_Z v1 it = some n1 →
    val_to_Z v2 it = some n2 →
    val_of_Z (bool_to_Z b) rit none = some v →
    eval_bin_op op (IntOp it) (IntOp it) σ v1 v2 v
  | ArithOpII (op : bin_op) (v1 v2 : val) (σ : state) (n1 n2 : Int) (it : int_type) (n : Int) (v : val) :
    (match op with
    | AddOp => some (n1 + n2)
    | SubOp => some (n1 - n2)
    | MulOp => some (n1 * n2)
    -- we need to take `quot` and `rem` here for the correct rounding
    -- behavior, i.e. rounding towards 0 (instead of `div` and `mod`,
    -- which round towards floor)
    | DivOp => if decide (n2 ≠ 0) then some (Z.quot n1 n2) else none
    -- Upstream TODO retained as policy A1's citation (RefinedC lang.v:313–316):
    -- TODO: Check the sideconditions here. In particular, min_int % -1 should
    -- be undefined for signed integers, see
    -- https://en.cppreference.com/w/c/language/operator_arithmetic.
    -- (Thanks to William Mansky for pointing this out.)
    -- Policy A1 (signed remainder): require a representable quotient as well.
    -- Ratification, witness and the draft upstream report (not submitted): RefinedC/Caesium/CORRESPONDENCE.md.
    | ModOp => if decide (n2 ≠ 0 ∧ Z.quot n1 n2 ∈ it) then some (Z.rem n1 n2) else none
    | AndOp => some (Z.land n1 n2)
    | OrOp => some (Z.lor n1 n2)
    | XorOp => some (Z.lxor n1 n2)
    -- For shift operators (`ShlOp` and `ShrOp`), behaviors are defined if:
    --    - lhs is nonnegative, and
    --    - rhs (also nonnegative) is less than the number of bits in lhs.
    --    See: https://en.cppreference.com/w/c/language/operator_arithmetic, "Shift operators".
    | ShlOp => if decide (0 ≤ n1 ∧ 0 ≤ n2 ∧ n2 < bits_per_int it) then some (n1 ≪ n2) else none
    -- NOTE: when lhs is negative, Coq's `≫` is not semantically equivalent to C's `>>`.
    --    Counterexample: Coq `-1000 ≫ 10 = 0`; C `-1000 >> 10 == -1`.
    --    This is because `≫` is implemented by `Z.div`.
    --    (The port's note: Coq's `Z.shiftr` floors, so `-1000 ≫ 10 = -1` there too; the statement is unaffected.)
    -- Policy B1, a behaviour-adding extension over upstream: upstream's condition is
    -- `0 ≤ n1 ∧ 0 ≤ n2 < bits_per_int it`, so a negative lhs is stuck there; here it is defined too, as the
    -- arithmetic shift (the pinned driver's SHR_signed_negative). The count bounds remain. Every shift upstream
    -- defines has the same result here. Record: RefinedC/Caesium/CORRESPONDENCE.md.
    | ShrOp => if decide (0 ≤ n2 ∧ n2 < bits_per_int it) then some (n1 ≫ n2) else none
    | _ => none) = some n →
    val_to_Z v1 it = some n1 →
    val_to_Z v2 it = some n2 →
    val_of_Z (if it_signed it then n else Z.modulo n (int_modulus it)) it none = some v →
    eval_bin_op op (IntOp it) (IntOp it) σ v1 v2 v
  | CommaOp (ot1 ot2 : op_type) (σ : state) (v1 v2 : val) :
    eval_bin_op Comma ot1 ot2 σ v1 v2 v2
export eval_bin_op (PtrOffsetOpIP PtrNegOffsetOpIP PtrDiffOpPP CmpOpPP RelOpPP RelOpII ArithOpII CommaOp)

inductive eval_un_op : un_op → op_type → state → val → val → Prop
  | CastOpII (itt its : int_type) (σ : state) (vs vt : val) (i : Int) :
    val_to_Z vs its = some i →
    val_of_Z i itt (val_to_byte_prov vs) = some vt →
    eval_un_op (CastOp (IntOp itt)) (IntOp its) σ vs vt
  | CastOpPP (σ : state) (vs : val) (l : loc) :
    val_to_loc vs = some l →
    eval_un_op (CastOp PtrOp) PtrOp σ vs vs
  | CastOpPI (it : int_type) (σ : state) (vs vt : val) (l : loc) (p : Option alloc_id) :
    val_to_loc vs = some l →
    l.1 = ProvAlloc p →
    val_of_Z l.2 it p = some vt →
    block_alive l σ.st_heap →
    eval_un_op (CastOp (IntOp it)) PtrOp σ vs vt
  | CastOpPIFn (it : int_type) (σ : state) (vs vt : val) (l : loc) :
    val_to_loc vs = some l →
    l.1 = ProvFnPtr →
    val_of_Z l.2 it none = some vt →
    is_Some (σ.st_fntbl !! l.2) →
    eval_un_op (CastOp (IntOp it)) PtrOp σ vs vt
  | CastOpPINull (it : int_type) (σ : state) (vs vt : val) (l : loc) :
    val_to_loc vs = some l →
    l = NULL_loc →
    val_of_Z 0 it none = some vt →
    eval_un_op (CastOp (IntOp it)) PtrOp σ vs vt
  | CastOpIP (it : int_type) (σ : state) (vs vt : val) (l l' : loc) (a : Int) :
    val_to_Z vs it = some a →
    l = (ProvAlloc (val_to_byte_prov vs), a) →
    -- This is using that the address 0 is never alive.
    l' = (if decide (valid_ptr l σ.st_heap) then l else
            (if decide (a = 0) then NULL_loc else
               if decide (is_Some (σ.st_fntbl !! l.2)) then
                 (ProvFnPtr, a)
               else
                 (ProvAlloc none, a))) →
    val_of_loc l' = vt →
    eval_un_op (CastOp PtrOp) (IntOp it) σ vs vt
  | CastOpB (ot : op_type) (σ : state) (vs vt : val) (b : Bool) :
    cast_to_bool ot vs σ.st_heap = some b →
    vt = val_of_bool b →
    eval_un_op (CastOp BoolOp) ot σ vs vt
  | CastOpBI (it : int_type) (σ : state) (vs vt : val) (b : Bool) :
    val_to_bool vs = some b →
    val_of_Z (bool_to_Z b) it none = some vt →
    eval_un_op (CastOp (IntOp it)) BoolOp σ vs vt
  | NegOpI (it : int_type) (σ : state) (vs vt : val) (n : Int) :
    val_to_Z vs it = some n →
    val_of_Z (-n) it none = some vt →
    eval_un_op NegOp (IntOp it) σ vs vt
  | NotIntOpI (it : int_type) (σ : state) (vs vt : val) (n : Int) :
    val_to_Z vs it = some n →
    val_of_Z (if it_signed it then Z.lnot n else Z_lunot (bits_per_int it) n) it none = some vt →
    eval_un_op NotIntOp (IntOp it) σ vs vt
export eval_un_op (CastOpII CastOpPP CastOpPI CastOpPIFn CastOpPINull CastOpIP CastOpB CastOpBI NegOpI NotIntOpI)

/-! *** Evaluation of Expressions -/

/-- The `let start_st`/`end_st`/`end_expr` of `DerefS` and the four `let`s of `AssignS` are inlined at their single use
(a `let` in a constructor's type is rejected by Lean's kernel — `(kernel) invalid return type`, the
ledger's two Lean-forced rows, D-8). -/
inductive expr_step : expr → state → List Empty → runtime_expr → state → List runtime_expr → Prop
  | SkipES (v : val) (σ : state) :
    expr_step (SkipE (Val v)) σ [] (Val v) σ []
  | UnOpS (op : un_op) (v : val) (σ : state) (v' : val) (ot : op_type) :
    eval_un_op op ot σ v v' →
    expr_step (UnOp op ot (Val v)) σ [] (Val v') σ []
  | BinOpS (op : bin_op) (v1 v2 : val) (σ : state) (v' : val) (ot1 ot2 : op_type) :
    eval_bin_op op ot1 ot2 σ v1 v2 v' →
    expr_step (BinOp op ot1 ot2 (Val v1) (Val v2)) σ [] (Val v') σ []
  | DerefS (o : order) (v : val) (l : loc) (ot : op_type) (v' : val) (σ : state) (mc : Bool) :
    val_to_loc v = some l →
    heap_at l (ot_layout ot) v' (fun st => ∃ n, st = if let Na2Ord := o then RSt (n + 1) else RSt n) σ.st_heap.hs_heap →
    expr_step (Deref o ot mc (Val v)) σ []
      ((if let Na1Ord := o then
          Deref Na2Ord ot mc (Val v)
        else
          Val (if mc then mem_cast v' ot (dom σ.st_fntbl, σ.st_heap) else v') : expr))
      (heap_fmap (heap_upd l v' (fun st =>
          match o, st with
          | Na1Ord, some (RSt n)     => RSt (n + 1)
          | Na2Ord, some (RSt (n + 1)) => RSt n
          | ScOrd , some st          => st
          |  _    , _                => WSt -- unreachable
          )) σ) []
  -- TODO: look at CAS and see whether it makes sense. Also allow
  -- comparing pointers? (see lambda rust)
  -- corresponds to atomic_compare_exchange_strong, see https://en.cppreference.com/w/c/atomic/atomic_compare_exchange
  | CasFailS (l1 l2 : loc) (vo ve : val) (σ : state) (z1 z2 : Int) (v1 v2 v3 : val) (ot : op_type) :
    val_to_loc v1 = some l1 →
    heap_at l1 (ot_layout ot) vo (fun st => ∃ n, st = RSt n) σ.st_heap.hs_heap →
    val_to_loc v2 = some l2 →
    heap_at l2 (ot_layout ot) ve (fun st => st = RSt 0) σ.st_heap.hs_heap →
    val_to_Z_ot vo ot = some z1 →
    val_to_Z_ot ve ot = some z2 →
    has_layout_val v3 (ot_layout ot) →
    (ot_layout ot).ly_size ≤ bytes_per_addr →
    z1 ≠ z2 →
    expr_step (CAS ot (Val v1) (Val v2) (Val v3)) σ []
              (Val (val_of_bool false)) (heap_fmap (heap_upd l2 vo (fun _ => RSt 0)) σ) []
  | CasSucS (l1 l2 : loc) (ot : op_type) (vo ve : val) (σ : state) (z1 z2 : Int) (v1 v2 v3 : val) :
    val_to_loc v1 = some l1 →
    heap_at l1 (ot_layout ot) vo (fun st => st = RSt 0) σ.st_heap.hs_heap →
    val_to_loc v2 = some l2 →
    heap_at l2 (ot_layout ot) ve (fun st => ∃ n, st = RSt n) σ.st_heap.hs_heap →
    val_to_Z_ot vo ot = some z1 →
    val_to_Z_ot ve ot = some z2 →
    has_layout_val v3 (ot_layout ot) →
    (ot_layout ot).ly_size ≤ bytes_per_addr →
    z1 = z2 →
    expr_step (CAS ot (Val v1) (Val v2) (Val v3)) σ []
              (Val (val_of_bool true)) (heap_fmap (heap_upd l1 v3 (fun _ => RSt 0)) σ) []
  | CallS (lsa lsv : List loc) (σ : state) (hs' hs'' : heap_state) (vf : val) (vs : List val) (f : loc) (rf : runtime_function) (fn fn' : function) (a : addr) :
    val_to_loc vf = some f →
    f = fn_loc a →
    σ.st_fntbl !! a = some fn →
    lsa.length = fn.f_args.length →
    lsv.length = fn.f_local_vars.length →
    -- substitute the variables in fn with the corresponding locations
    fn' = subst_function (zip (fn.f_args.*1 ++ fn.f_local_vars.*1) (List.map val_of_loc (lsa ++ lsv))) fn →
    -- check the layout of the arguments
    Forall2 has_layout_val vs fn.f_args.*2 →
    -- ensure that locations are aligned
    Forall2 has_layout_loc lsa fn.f_args.*2 →
    Forall2 has_layout_loc lsv fn.f_local_vars.*2 →
    -- initialize the local vars to poison
    alloc_new_blocks σ.st_heap StackAlloc lsv (List.map (fun p => replicate p.2.ly_size MPoison) fn.f_local_vars) hs' →
    -- initialize the arguments with the supplied values
    alloc_new_blocks hs' StackAlloc lsa vs hs'' →
    -- add used blocks allocations
    rf = { rf_fn := fn', rf_locs := zip lsa fn.f_args.*2 ++ zip lsv fn.f_local_vars.*2 } →
    expr_step (Call (Val vf) (List.map Val vs)) σ [] (to_rtstmt rf (Goto fn'.f_init)) { st_heap := hs'', st_fntbl := σ.st_fntbl } []
  | CallFailS (σ : state) (vf : val) (vs : List val) (f : loc) (fn : function) (a : addr) :
    val_to_loc vf = some f →
    f = fn_loc a →
    σ.st_fntbl !! a = some fn →
    Forall2 has_layout_val vs fn.f_args.*2 →
    expr_step (Call (Val vf) (List.map Val vs)) σ [] AllocFailed σ []
  | ConcatS (vs : List val) (σ : state) :
    expr_step (Concat (List.map Val vs)) σ [] (Val (mjoin vs)) σ []
  | CopyAllocIdS (σ : state) (v1 v2 : val) (a : Int) (it : int_type) (l : loc) :
    val_to_Z v1 it = some a →
    val_to_loc v2 = some l →
    valid_ptr (l.1, a) σ.st_heap →
    expr_step (CopyAllocId (IntOp it) (Val v1) (Val v2)) σ [] (Val (val_of_loc (l.1, a))) σ []
  | IfES (v : val) (ot : op_type) (e1 e2 : expr) (b : Bool) (σ : state) :
    cast_to_bool ot v σ.st_heap = some b →
    expr_step (IfE ot (Val v) e1 e2) σ [] (if b then (e1 : runtime_expr) else (e2 : runtime_expr)) σ []
  | AllocS (v : val) (l : loc) (ly : layout) (σ : state) (hs' : heap_state) :
    has_layout_val v ly →
    has_layout_loc l ly →
    alloc_new_block σ.st_heap HeapAlloc l v hs' →
    expr_step (Alloc ly (Val v)) σ [] (Val (val_of_loc l)) { st_heap := hs', st_fntbl := σ.st_fntbl } []
  | AllocFailS (v : val) (ly : layout) (σ : state) :
    has_layout_val v ly →
    expr_step (Alloc ly (Val v)) σ [] AllocFailed σ []
  -- no rule for StuckE
export expr_step (SkipES UnOpS BinOpS DerefS CasFailS CasSucS CallS CallFailS ConcatS CopyAllocIdS IfES AllocS AllocFailS)

/-! *** Evaluation of statements -/
inductive stmt_step : stmt → runtime_function → state → List Empty → runtime_expr → state → List runtime_expr → Prop
  | AssignS (o : order) (rf : runtime_function) (σ : state) (s : stmt) (v1 v2 : val) (l : loc) (v' : val) (ot : op_type) :
    val_to_loc v1 = some l →
    has_layout_val v2 (ot_layout ot) →
    heap_at l (ot_layout ot) v' (fun st => st = if let Na2Ord := o then WSt else RSt 0) σ.st_heap.hs_heap →
    stmt_step (Assign o ot (Val v1) (Val v2) s) rf σ []
      (to_rtstmt rf (if let Na1Ord := o then Assign Na2Ord ot (Val v1) (Val v2) s else s))
      (heap_fmap (heap_upd l (if let Na1Ord := o then v' else v2) (fun _ => if let Na1Ord := o then WSt else RSt 0)) σ) []
  | IfSS (ot : op_type) (join : Option label) (v : val) (s1 s2 : stmt) (rf : runtime_function) (σ : state) (b : Bool) :
    cast_to_bool ot v σ.st_heap = some b →
    stmt_step (IfS ot join (Val v) s1 s2) rf σ [] (to_rtstmt rf ((if b then s1 else s2))) σ []
  | SwitchS (rf : runtime_function) (σ : state) (v : val) (n : Int) (m : gmap Int Nat) (bs : List stmt) (s «def» : stmt) (it : int_type) :
    val_to_Z v it = some n →
    (∀ i : Nat, m !! n = some i → is_Some (bs !! i)) →
    stmt_step (Switch it (Val v) m bs «def») rf σ [] (to_rtstmt rf ((m !! n >>= fun i => bs !! i).getD «def»)) σ []
  | GotoS (rf : runtime_function) (σ : state) (b : label) (s : stmt) :
    rf.rf_fn.f_code !! b = some s →
    stmt_step (Goto b) rf σ [] (to_rtstmt rf s) σ []
  | ReturnS (rf : runtime_function) (σ : state) (hs : heap_state) (v : val) :
    free_blocks σ.st_heap StackAlloc rf.rf_locs hs → -- Deallocate the stack.
    stmt_step (Return (Val v)) rf σ [] (Val v) { st_fntbl := σ.st_fntbl, st_heap := hs } []
  | FreeS (ly : layout) (v : val) (l : loc) (s : stmt) (rf : runtime_function) (σ : state) (hs' : heap_state) :
    val_to_loc v = some l →
    has_layout_loc l ly →
    free_block σ.st_heap HeapAlloc l ly hs' →
    stmt_step (Free ly (Val v) s) rf σ [] (to_rtstmt rf s) { st_fntbl := σ.st_fntbl, st_heap := hs' } []
  | SkipSS (rf : runtime_function) (σ : state) (s : stmt) :
    stmt_step (SkipS s) rf σ [] (to_rtstmt rf s) σ []
  | ExprSS (rf : runtime_function) (σ : state) (s : stmt) (v : val) :
    stmt_step (ExprS (Val v) s) rf σ [] (to_rtstmt rf s) σ []
  -- no rule for StuckS
export stmt_step (AssignS IfSS SwitchS GotoS ReturnS FreeS SkipSS ExprSS)

/-! *** Evaluation of runtime_expr -/
/-- lang.v:535: `Inductive runtime_step`. One head step of the machine: an expression step (`expr_step`), a statement
step inside a function's frame (`stmt_step`), or the allocation-failure state stepping to itself. The arguments are
the term and the state before the step, the observations (none: their type is `Empty`), the term and the state after
it, and the forked threads. `RefinedC.Iris` closes it under evaluation contexts to give the program logic its
language. -/
inductive runtime_step : runtime_expr → state → List Empty → runtime_expr → state → List runtime_expr → Prop
  | ExprStep (e : expr) (σ : state) (κs : List Empty) (e' : runtime_expr) (σ' : state) (efs : List runtime_expr) :
    expr_step e σ κs e' σ' efs →
    runtime_step (to_rtexpr e) σ κs e' σ' efs
  | StmtStep (s : stmt) (rf : runtime_function) (σ : state) (κs : List Empty) (e' : runtime_expr) (σ' : state) (efs : List runtime_expr) :
    stmt_step s rf σ κs e' σ' efs →
    runtime_step (to_rtstmt rf s) σ κs e' σ' efs
  | AllocFailedStep (σ : state) :
    -- Alloc failure is nb, not ub so we go into an infinite loop
    runtime_step AllocFailed σ [] AllocFailed σ []
export runtime_step (ExprStep StmtStep AllocFailedStep)

theorem expr_step_preserves_invariant (e1 : expr) (e2 : runtime_expr) (σ1 σ2 : state) (κs : List Empty) (efs : List runtime_expr) :
    expr_step e1 σ1 κs e2 σ2 efs →
    heap_state_invariant σ1.st_heap →
    heap_state_invariant σ2.st_heap := by
  intro hstep hinv
  cases hstep with
  | SkipES v σ => exact hinv
  | UnOpS op v σ v' ot _ => exact hinv
  | BinOpS op v1 v2 σ v' ot1 ot2 _ => exact hinv
  | DerefS o v l ot v' σ mc _ hat =>
    obtain ⟨_, _, _, hlookup⟩ := hat
    exact heap_update_heap_state_invariant _ _ _ _ _ _ _ _ hinv hlookup (fun _ => rfl) rfl
  | CasFailS l1 l2 vo ve σ z1 z2 v1 v2 v3 ot _ hat1 _ hat2 _ _ _ _ _ =>
    obtain ⟨_, _, hvo, _⟩ := hat1
    obtain ⟨_, _, hve, hlookup⟩ := hat2
    exact heap_update_heap_state_invariant _ _ _ _ _ _ _ _ hinv hlookup (fun _ => rfl) (hve.trans hvo.symm)
  | CasSucS l1 l2 ot vo ve σ z1 z2 v1 v2 v3 _ hat1 _ _ _ _ hv3 _ _ =>
    obtain ⟨_, _, hvo, hlookup⟩ := hat1
    exact heap_update_heap_state_invariant _ _ _ _ _ _ _ _ hinv hlookup (fun _ => rfl) (hvo.trans hv3.symm)
  | CallS lsa lsv σ hs' hs'' vf vs f rf fn fn' a _ _ _ _ _ _ _ _ _ hb1 hb2 _ =>
    exact alloc_new_blocks_invariant _ _ _ _ _ hb2 (alloc_new_blocks_invariant _ _ _ _ _ hb1 hinv)
  | CallFailS σ vf vs f fn a _ _ _ _ => exact hinv
  | ConcatS vs σ => exact hinv
  | CopyAllocIdS σ v1 v2 a it l _ _ _ => exact hinv
  | IfES v ot e1 e2 b σ _ => exact hinv
  | AllocS v l ly σ hs' _ _ hb => exact alloc_new_block_invariant _ _ _ _ _ hb hinv
  | AllocFailS v ly σ _ => exact hinv

theorem stmt_step_preserves_invariant (s : stmt) (rf : runtime_function) (e : runtime_expr) (σ1 σ2 : state) (κs : List Empty) (efs : List runtime_expr) :
    stmt_step s rf σ1 κs e σ2 efs →
    heap_state_invariant σ1.st_heap →
    heap_state_invariant σ2.st_heap := by
  intro hstep hinv
  cases hstep with
  | AssignS o rf σ s v1 v2 l v' ot _ hv2 hat =>
    obtain ⟨_, _, hv', hlookup⟩ := hat
    apply heap_update_heap_state_invariant _ l.2 v' _ _ _ (fun o => o.getD ((prov_alloc_id l.1).getD dummy_alloc_id)) _ hinv hlookup (fun _ => rfl)
    cases o
    · exact hv'.trans hv2.symm
    · rfl
    · exact hv'.trans hv2.symm
  | IfSS ot join v s1 s2 rf σ b _ => exact hinv
  | SwitchS rf σ v n m bs s «def» it _ _ => exact hinv
  | GotoS rf σ b s _ => exact hinv
  | ReturnS rf σ hs v hfree => exact free_blocks_invariant _ _ _ _ hfree hinv
  | FreeS ly v l s rf σ hs' _ _ hfree => exact free_block_invariant _ _ _ _ _ hfree hinv
  | SkipSS rf σ s => exact hinv
  | ExprSS rf σ s v => exact hinv

theorem runtime_step_preserves_invariant (e1 e2 : runtime_expr) (σ1 σ2 : state) (κs : List Empty) (efs : List runtime_expr) :
    runtime_step e1 σ1 κs e2 σ2 efs →
    heap_state_invariant σ1.st_heap →
    heap_state_invariant σ2.st_heap := by
  intro hstep
  cases hstep with
  | ExprStep e σ κs e' σ' efs h => exact expr_step_preserves_invariant _ _ _ _ _ _ h
  | StmtStep s rf σ κs e' σ' efs h => exact stmt_step_preserves_invariant _ _ _ _ _ _ _ h
  | AllocFailedStep σ => exact id

/-! *** evaluation contexts -/
/-! for expressions -/
inductive expr_ectx : Type
  | UnOpCtx (op : un_op) (ot : op_type)
  | BinOpLCtx (op : bin_op) (ot1 ot2 : op_type) (e2 : runtime_expr)
  | BinOpRCtx (op : bin_op) (ot1 ot2 : op_type) (v1 : val)
  | CopyAllocIdLCtx (ot1 : op_type) (e2 : runtime_expr)
  | CopyAllocIdRCtx (ot1 : op_type) (v1 : val)
  | DerefCtx (o : order) (ot : op_type) (memcast : Bool)
  | CallLCtx (args : List runtime_expr)
  | CallRCtx (f : val) (vl : List val) (el : List runtime_expr)
  | CASLCtx (ot : op_type) (e2 e3 : runtime_expr)
  | CASMCtx (ot : op_type) (v1 : val) (e3 : runtime_expr)
  | CASRCtx (ot : op_type) (v1 v2 : val)
  | ConcatCtx (vs : List val) (es : List runtime_expr)
  | IfECtx (ot : op_type) (e2 e3 : runtime_expr)
  | AllocCtx (ly : layout)
  | SkipECtx
export expr_ectx (UnOpCtx BinOpLCtx BinOpRCtx CopyAllocIdLCtx CopyAllocIdRCtx DerefCtx CallLCtx CallRCtx CASLCtx CASMCtx
  CASRCtx ConcatCtx IfECtx AllocCtx SkipECtx)

def expr_fill_item (Ki : expr_ectx) (e : runtime_expr) : rtexpr :=
  match Ki with
  | UnOpCtx op ot => RTUnOp op ot e
  | BinOpLCtx op ot1 ot2 e2 => RTBinOp op ot1 ot2 e e2
  | BinOpRCtx op ot1 ot2 v1 => RTBinOp op ot1 ot2 (Val v1) e
  | CopyAllocIdLCtx ot1 e2 => RTCopyAllocId ot1 e e2
  | CopyAllocIdRCtx ot1 v1 => RTCopyAllocId ot1 (Val v1) e
  | DerefCtx o ot mc => RTDeref o ot mc e
  | CallLCtx args => RTCall e args
  | CallRCtx f vl el => RTCall (Val f) ((List.map Expr (List.map RTVal vl)) ++ e :: el)
  | CASLCtx ot e2 e3 => RTCAS ot e e2 e3
  | CASMCtx ot v1 e3 => RTCAS ot (Val v1) e e3
  | CASRCtx ot v1 v2 => RTCAS ot (Val v1) (Val v2) e
  | ConcatCtx vs es => RTConcat ((List.map Expr (List.map RTVal vs)) ++ e :: es)
  | IfECtx ot e2 e3 => RTIfE ot e e2 e3
  | AllocCtx ly => RTAlloc ly e
  | SkipECtx => RTSkipE e

/-! Statements -/
inductive stmt_ectx : Type
  -- Assignment is evalutated right to left, otherwise we need to split contexts
  | AssignRCtx (o : order) (ot : op_type) (e1 : expr) (s : stmt)
  | AssignLCtx (o : order) (ot : op_type) (v2 : val) (s : stmt)
  | ReturnCtx
  | FreeCtx (ly : layout) (s : stmt)
  | IfSCtx (ot : op_type) (join : Option label) (s1 s2 : stmt)
  | SwitchCtx (it : int_type) (m : gmap Int Nat) (bs : List stmt) («def» : stmt)
  | ExprSCtx (s : stmt)
export stmt_ectx (AssignRCtx AssignLCtx ReturnCtx FreeCtx IfSCtx SwitchCtx ExprSCtx)

def stmt_fill_item (Ki : stmt_ectx) (e : runtime_expr) : rtstmt :=
  match Ki with
  | AssignRCtx o ot e1 s => RTAssign o ot e1 e s
  | AssignLCtx o ot v2 s => RTAssign o ot e (Val v2) s
  | ReturnCtx => RTReturn e
  | FreeCtx ly s => RTFree ly e s
  | IfSCtx ot join s1 s2 => RTIfS ot join e s1 s2
  | SwitchCtx it m bs «def» => RTSwitch it e m bs «def»
  | ExprSCtx s => RTExprS e s
def to_val (e : runtime_expr) : Option val :=
  match e with
  | Expr (RTVal v) => some v
  | _ => none

def of_val (v : val) : runtime_expr := Expr (RTVal v)

inductive lang_ectx : Type
  | ExprCtx (E : expr_ectx)
  | StmtCtx (E : stmt_ectx) (rf : runtime_function)
export lang_ectx (ExprCtx StmtCtx)

def lang_fill_item (Ki : lang_ectx) (e : runtime_expr) : runtime_expr :=
  match Ki with
  | ExprCtx E => Expr (expr_fill_item E e)
  | StmtCtx E rf => Stmt rf (stmt_fill_item E e)

theorem list_expr_val_eq_inv (vl1 vl2 : List val) (e1 e2 : runtime_expr) (el1 el2 : List runtime_expr) :
    to_val e1 = none → to_val e2 = none →
    (List.map Expr (List.map RTVal vl1)) ++ e1 :: el1 = (List.map Expr (List.map RTVal vl2)) ++ e2 :: el2 →
    vl1 = vl2 ∧ e1 = e2 ∧ el1 = el2 := by
  induction vl1 generalizing vl2 with
  | nil =>
    intro h1 h2 h
    cases vl2 with
    | nil => simp_all
    | cons v vl2 => simp at h; rw [h.1] at h1; simp [to_val] at h1
  | cons v vl1 ih =>
    intro h1 h2 h
    cases vl2 with
    | nil => simp at h; rw [← h.1] at h2; simp [to_val] at h2
    | cons v' vl2 =>
      simp only [List.map, List.cons_append, List.cons.injEq, runtime_expr.Expr.injEq, rtexpr.RTVal.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := ih vl2 h1 h2 h
      exact ⟨rfl, rfl, rfl⟩

theorem list_expr_val_eq_false (vl1 vl2 : List val) (e : runtime_expr) (el : List runtime_expr) :
    to_val e = none → List.map to_rtexpr (List.map Val vl1) = (List.map Expr (List.map RTVal vl2)) ++ e :: el → False := by
  intro He
  induction vl2 generalizing vl1 with
  | nil =>
    intro h
    cases vl1 with
    | nil => simp at h
    | cons v vl1 =>
      simp only [List.map, to_rtexpr, List.nil_append, List.cons.injEq] at h
      rw [← h.1] at He; simp [to_val] at He
  | cons v vl2 ih =>
    intro h
    cases vl1 with
    | nil => simp at h
    | cons v' vl1 =>
      simp only [List.map, to_rtexpr, List.cons_append, List.cons.injEq] at h
      exact ih vl1 h.2

theorem of_to_val (e : runtime_expr) (v : val) : to_val e = some v → Expr (RTVal v) = e := by
  cases e with
  | Expr re => cases re <;> simp [to_val]; intro h; rw [h]
  | _ => simp [to_val]

theorem val_stuck (e1 : runtime_expr) (σ1 : state) (κ : List Empty) (e2 : runtime_expr) (σ2 : state) (ef : List runtime_expr) :
    runtime_step e1 σ1 κ e2 σ2 ef → to_val e1 = none := by
  intro h
  cases h with
  | ExprStep e _ _ _ _ _ hs => cases hs <;> simp [to_rtexpr, to_val]
  | StmtStep s _ _ _ _ _ _ _ => simp [to_rtstmt, to_val]
  | AllocFailedStep => simp [to_val]

theorem fill_item_inj (Ki : lang_ectx) : Function.Injective (lang_fill_item Ki) := by
  intro e1 e2 h
  cases Ki with
  | ExprCtx E => cases E <;> simp_all [lang_fill_item, expr_fill_item]
  | StmtCtx E rf => cases E <;> simp_all [lang_fill_item, stmt_fill_item]

theorem fill_item_val (Ki : lang_ectx) (e : runtime_expr) :
    is_Some (to_val (lang_fill_item Ki e)) → is_Some (to_val e) := by
  intro ⟨v, hv⟩
  cases Ki with
  | ExprCtx E => cases E <;> simp [lang_fill_item, expr_fill_item, to_val] at hv
  | StmtCtx E rf => cases E <;> simp [lang_fill_item, stmt_fill_item, to_val] at hv

/-- Proof tooling (not an item): split `h : a₁ = b₁ ∧ … ∧ aₙ = bₙ`, substituting every conjunct that equates a variable;
what is left of `h` is its last non-variable conjunct. -/
local macro "subst_conj" h:ident : tactic =>
  `(tactic| (repeat' (first | (obtain ⟨hx, $h:ident⟩ := $h; subst hx) | (obtain ⟨_, $h:ident⟩ := $h)); try subst $h))

theorem fill_item_no_val_inj (Ki1 Ki2 : lang_ectx) (e1 e2 : runtime_expr) :
    to_val e1 = none → to_val e2 = none →
    lang_fill_item Ki1 e1 = lang_fill_item Ki2 e2 → Ki1 = Ki2 := by
  intro He1 He2 h
  cases Ki1 with
  | ExprCtx E1 =>
    cases Ki2 with
    | StmtCtx E2 rf2 => cases E1 <;> cases E2 <;> simp [lang_fill_item] at h
    | ExprCtx E2 =>
      cases E1 <;> cases E2 <;> simp only [lang_fill_item, expr_fill_item, coerce_rtexpr, to_rtexpr, runtime_expr.Expr.injEq,
        rtexpr.RTVal.injEq, rtexpr.RTUnOp.injEq, rtexpr.RTBinOp.injEq, rtexpr.RTCopyAllocId.injEq,
        rtexpr.RTDeref.injEq, rtexpr.RTCall.injEq, rtexpr.RTCAS.injEq, rtexpr.RTConcat.injEq, rtexpr.RTIfE.injEq,
        rtexpr.RTAlloc.injEq, rtexpr.RTSkipE.injEq, reduceCtorEq] at h
      all_goals subst_conj h
      all_goals first
        | rfl
        | (simp [to_val] at He1; done)
        | (simp [to_val] at He2; done)
        | (obtain ⟨rfl, rfl, rfl⟩ := list_expr_val_eq_inv _ _ _ _ _ _ He1 He2 h; rfl)
  | StmtCtx E1 rf1 =>
    cases Ki2 with
    | ExprCtx E2 => cases E1 <;> cases E2 <;> simp [lang_fill_item] at h
    | StmtCtx E2 rf2 =>
      cases E1 <;> cases E2 <;> simp only [lang_fill_item, stmt_fill_item, coerce_rtexpr, to_rtexpr, runtime_expr.Stmt.injEq,
        rtstmt.RTReturn.injEq, rtstmt.RTIfS.injEq, rtstmt.RTSwitch.injEq, rtstmt.RTAssign.injEq,
        rtstmt.RTFree.injEq, rtstmt.RTExprS.injEq, runtime_expr.Expr.injEq, rtexpr.RTVal.injEq, to_rtexpr_eq_iff,
        reduceCtorEq] at h
      all_goals subst_conj h
      all_goals first
        | rfl
        | (simp [to_val] at He1; done)
        | (simp [to_val] at He2; done)

theorem expr_ctx_step_val (Ki : lang_ectx) (e : runtime_expr) (σ1 : state) (κ : List Empty) (e2 : runtime_expr) (σ2 : state) (ef : List runtime_expr) :
    runtime_step (lang_fill_item Ki e) σ1 κ e2 σ2 ef → is_Some (to_val e) := by
  intro h
  cases hv : to_val e with
  | some v => exact ⟨v, rfl⟩
  | none =>
    exfalso
    generalize hfill : lang_fill_item Ki e = e1 at h
    cases h with
    | ExprStep e' _ _ _ _ _ hs =>
      replace heq := hfill.symm
      cases Ki with
      | StmtCtx E rf => rw [to_rtexpr.eq_def] at heq; cases E <;> simp [lang_fill_item] at heq
      | ExprCtx E =>
        cases hs <;> cases E <;> simp only [to_rtexpr, lang_fill_item, expr_fill_item, coerce_rtexpr,
          runtime_expr.Expr.injEq, rtexpr.RTVal.injEq, rtexpr.RTUnOp.injEq, rtexpr.RTBinOp.injEq,
          rtexpr.RTCopyAllocId.injEq, rtexpr.RTDeref.injEq, rtexpr.RTCall.injEq, rtexpr.RTCAS.injEq,
          rtexpr.RTConcat.injEq, rtexpr.RTIfE.injEq, rtexpr.RTAlloc.injEq, rtexpr.RTSkipE.injEq, reduceCtorEq] at heq
        all_goals subst_conj heq
        all_goals first
          | (simp [to_val] at hv; done)
          | exact list_expr_val_eq_false _ _ _ _ hv heq
    | StmtStep s _ _ _ _ _ _ hs =>
      replace heq := hfill.symm
      cases Ki with
      | ExprCtx E => simp only [to_rtstmt, lang_fill_item, reduceCtorEq] at heq
      | StmtCtx E rf =>
        cases hs <;> cases E <;> simp only [to_rtstmt, to_rtexpr, lang_fill_item, stmt_fill_item, coerce_rtexpr,
          runtime_expr.Stmt.injEq, rtstmt.RTReturn.injEq, rtstmt.RTIfS.injEq, rtstmt.RTSwitch.injEq,
          rtstmt.RTAssign.injEq, rtstmt.RTFree.injEq, rtstmt.RTExprS.injEq, runtime_expr.Expr.injEq,
          rtexpr.RTVal.injEq, reduceCtorEq] at heq
        all_goals subst_conj heq
        all_goals (simp [to_val] at hv; done)
    | AllocFailedStep => cases Ki <;> simp [lang_fill_item] at hfill

/-- The one content of `c_lang_mixin` (lang.v:714–717, `EctxiLanguageMixin of_val to_val lang_fill_item runtime_step`)
with no Coq lemma of its own: its field `mixin_to_of_val` (discharged there by `split => //`); the other six fields are
`of_to_val`, `val_stuck`, `fill_item_val`, `fill_item_inj`, `fill_item_no_val_inj`, `expr_ctx_step_val` above. Stated here so
that the split (`c_lang_mixin`, `c_ectxi_lang`, `c_ectx_lang`, `c_lang` to `RefinedC/Iris/`) leaves nothing Iris-free behind. -/
theorem to_of_val (v : val) : to_val (of_val v) = some v := rfl
-- `c_lang_mixin`, `c_ectxi_lang`, `c_ectx_lang`, `c_lang` (lang.v:714–720): the Iris language instance — the recorded
-- SPLIT to `RefinedC/Iris/` (its Iris-free content is `to_of_val` and the six lemmas above).

/-! * Useful instances and canonical structures -/

instance mbyte_inhabited : Inhabited mbyte := ⟨MPoison⟩
instance val_inhabited : Inhabited val := inferInstance
instance expr_inhabited : Inhabited expr := ⟨Val default⟩
instance stmt_inhabited : Inhabited stmt := ⟨Goto "a"⟩
instance function_inhabited : Inhabited function :=
  ⟨{ f_args := [], f_local_vars := [], f_code := ∅, f_init := "" }⟩
instance heap_state_inhabited : Inhabited heap_state :=
  ⟨{ hs_heap := default, hs_allocs := default }⟩
instance state_inhabited : Inhabited state :=
  ⟨{ st_heap := default, st_fntbl := default }⟩

-- `mbyteO`, `functionO`, `locO`, `alloc_idO`, `layoutO`, `valO`, `exprO`, `allocationO` (lang.v:735–742): `leibnizO`
-- canonical structures, Iris OFE wrappers — recorded no-ops (the dictionary) belonging to the SPLIT.

end RefinedC.Caesium
