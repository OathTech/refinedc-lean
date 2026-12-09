import RefinedC.Typing.DirectAccess
import RefinedC.Typing.ControlTyping
import RefinedC.Typing.IntFacts
import RefinedC.Typing.InstalledFunction

/-!
COPY: cerberus-caesium b7c5a1fe3ae148e4f90c036a72b6045a85fde4bf,
CaesiumReadout/CaesiumReadout/Derivations/InitInt.lean,
CaesiumReadout/CaesiumReadout/Generated/InitIntSource.lean, and the byteOfInt
constructor in CoreCaesium/CoreCaesium/Quotation.lean.

The hand-built typing fixture and body derivation are unchanged. The generated
function literal is also retained: the automation tests inspect its expanded
statement syntax, so replacing it by the definitionally equal initIntFunction
would leave an initIntBody abbreviation under substitution. Its byte constructor
is copied locally with the same body; no quotation or Core module is imported.
The local equality below checks the two retained functions. Re-running the
producer and comparing its output remains a downstream integration check.

FOLLOWED: RefinedC 2e89846b, tutorial/t01_basic.c and the transcribed rules in
typing/programs.v, bytes.v, int.v, own.v and function.v (BSD).
-/

namespace RefinedC.Typing.Generated

/-- Local copy of the quotation serializer's byte constructor. -/
def byteOfInt (z : Int) : RefinedC.Caesium.byte :=
  { byte_val := RefinedC.Caesium.Z.modulo z RefinedC.Caesium.byte_modulus
    byte_constr := by
      have := RefinedC.Caesium.Z.modulo_pos_bound z RefinedC.Caesium.byte_modulus (by decide)
      constructor <;> omega }

noncomputable def quotedInitInt : RefinedC.Caesium.function :=
  RefinedC.Caesium.function.mk
    (@List.cons (Prod String RefinedC.Caesium.layout)
      (@Prod.mk String RefinedC.Caesium.layout "out"
        (RefinedC.Caesium.layout.Layout (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
          (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))
      (@List.nil (Prod String RefinedC.Caesium.layout)))
    (@List.nil (Prod String RefinedC.Caesium.layout))
    (@Std.ExtTreeMap.ofList String RefinedC.Caesium.stmt
      (@List.cons (Prod String RefinedC.Caesium.stmt)
        (@Prod.mk String RefinedC.Caesium.stmt "#0"
          (RefinedC.Caesium.stmt.Assign RefinedC.Caesium.order.Na1Ord
            (RefinedC.Caesium.op_type.IntOp
              (RefinedC.Caesium.int_type.IntType (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) Bool.true))
            (RefinedC.Caesium.expr.Deref RefinedC.Caesium.order.Na1Ord RefinedC.Caesium.op_type.PtrOp Bool.true (RefinedC.Caesium.expr.Var "out"))
            (RefinedC.Caesium.expr.Val
              (@List.cons RefinedC.Caesium.mbyte
                (RefinedC.Caesium.mbyte.MByte
                  (RefinedC.Typing.Generated.byteOfInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
                  (@Option.none Int))
                (@List.cons RefinedC.Caesium.mbyte
                  (RefinedC.Caesium.mbyte.MByte
                    (RefinedC.Typing.Generated.byteOfInt (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))
                    (@Option.none Int))
                  (@List.cons RefinedC.Caesium.mbyte
                    (RefinedC.Caesium.mbyte.MByte
                      (RefinedC.Typing.Generated.byteOfInt (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))
                      (@Option.none Int))
                    (@List.cons RefinedC.Caesium.mbyte
                      (RefinedC.Caesium.mbyte.MByte
                        (RefinedC.Typing.Generated.byteOfInt
                          (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))
                        (@Option.none Int))
                      (@List.nil RefinedC.Caesium.mbyte))))))
            (RefinedC.Caesium.stmt.Return (RefinedC.Caesium.expr.Val (@List.nil RefinedC.Caesium.mbyte)))))
        (@List.nil (Prod String RefinedC.Caesium.stmt)))
      (@Ord.compare String String.instOrd))
    "#0"

end RefinedC.Typing.Generated

namespace RefinedC.Typing.Corpus
open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium _root_.Iris Iris.BI Iris.ProofMode

def initIntBody (out : expr) : stmt :=
  Assign Na1Ord (IntOp i32) (Deref Na1Ord PtrOp true out) (Val (i2v 1 i32)) (Return (Val VOID))

def initIntFunction : function :=
  ⟨[("out", void_ptr)], [], Std.ExtTreeMap.ofList [("#0", initIntBody (Var "out"))], "#0"⟩

def initIntFrame (slot : loc) : runtime_function := installedFrame initIntFunction [slot] []

variable {GF : BundledGFunctors} [TypeG GF]

def initIntSpec (p : loc) : FnParams GF where
  fp_atys := [p @@ frac_ptr .Own (uninit (it_layout i32))]
  fp_Pa := iprop(True)
  fp_rtype := Unit
  fp_fr _ := ⟨uninit void_layout, (1 @@ int i32).ty_own .Own p⟩

theorem typed_init_int_body (slot p : loc) (Q : gmap label stmt) :
    (p @@ frac_ptr .Own (uninit (it_layout i32))).ty_own .Own slot ⊢
    typed_stmt (initIntBody (Val (val_of_loc slot))) initIntFunction [slot]
      (fn_ret_prop (initIntSpec (GF := GF) p).fp_fr) Q := by
  iintro Harg
  unfold initIntBody
  iapply type_assign (IntOp i32) _ _ Q _ initIntFunction [slot] _ Na1Ord
  iapply type_val
  iapply type_val_int
  isplit
  · exact pure_intro (by decide : (1 : Int) ∈ i32)
  isplit
  · exact pure_intro trivial
  iapply type_write_from_addr false _ (IntOp i32) _ _ _
  iapply type_addr_of_ptr
  iapply type_use_move slot (p @@ frac_ptr .Own (uninit (it_layout i32))) PtrOp true (by trivial) $$ Harg
  iintro %v Hslot Hval
  isimp only [with_refinement_mk, frac_ptr, frac_ptr_type] at Hval
  icases Hval with ⟨%hv, Hp⟩
  iexists p, OwnState.Own, uninit (it_layout i32)
  iframe %hv Hp
  iapply type_write_own_copy false ⊤ (1 @@ int i32) p (uninit (it_layout i32)) _ (IntOp i32) (hd := ⟨rfl⟩)
  liFromSyntaxProof
  isplit
  · exact pure_intro rfl
  iintro _ Hp
  iapply type_return Q (Val VOID) initIntFunction [slot] _
  iapply type_val
  have hv := RefinedC.Typing.type_void (GF := GF)
  unfold void at hv
  iapply hv
  simp only [initIntFunction, List.append_nil, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_left, List.foldr_cons, List.foldr_nil]
  isimp only [ot_layout] at Hslot
  iframe Hslot
  unfold fn_ret_prop
  iintro Hv
  imodintro
  iexists ()
  dsimp only [initIntSpec]
  iframe Hv Hp

theorem typed_init_int_function :
    ⊢ typed_function initIntFunction (initIntSpec (GF := GF)) := by
  unfold typed_function
  iintro %p
  isplit
  · exact pure_intro (.cons rfl .nil)
  iintro !> %lsa %lsv
  have ha : lsa.val.length = 1 := lsa.property
  obtain ⟨slot, ha⟩ : ∃ slot, lsa.val = [slot] := by
    cases hl : lsa.val with
    | nil => simp only [hl, List.length_nil] at ha; contradiction
    | cons slot ls =>
      have hz : ls.length = 0 := by simp only [hl, List.length_cons] at ha; omega
      exact ⟨slot, by rw [List.length_eq_zero_iff.mp hz]⟩
  have hv : lsv.val = [] := List.length_eq_zero_iff.mp lsv.property
  rw [ha, hv]
  simp only [initIntSpec, initIntFunction, BigSepL2.bigSepL2_cons.to_eq, BigSepL2.bigSepL2_nil.to_eq]
  iintro ⟨⟨Harg, _⟩, _, _⟩
  unfold introduce_typed_stmt
  simp only [List.append_nil, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_left]
  let Q : gmap label stmt := Functor.map (subst_stmt [("out", val_of_loc slot)]) initIntFunction.f_code
  have hc : Q !! "#0" = some (initIntBody (Val (val_of_loc slot))) := by
    change Q["#0"]? = _
    simp [Q, initIntFunction, Functor.map, initIntBody, subst_stmt, subst_l, subst,
      Std.ExtTreeMap.ofList_eq_foldl]
  have hg := type_goto Q "#0" initIntFunction [slot]
    (fn_ret_prop (initIntSpec (GF := GF) p).fp_fr) (initIntBody (Val (val_of_loc slot))) hc
  have hb := typed_init_int_body (GF := GF) slot p Q
  dsimp only [Q, initIntFunction, initIntSpec] at hg hb
  iapply hg
  iapply hb $$ Harg

end RefinedC.Typing.Corpus


namespace RefinedC.Typing.Corpus

/-- The expanded regression input and the hand-built proof fixture coincide. -/
theorem init_int_fixture_agrees : Generated.quotedInitInt = initIntFunction := by rfl

end RefinedC.Typing.Corpus
