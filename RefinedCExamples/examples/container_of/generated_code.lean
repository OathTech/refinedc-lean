import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.container_of.generated_code
/- Generated from [examples/container_of.c]. -/
section code
  def file_0 : String := "examples/container_of.c"
  def loc_2 : location_info := LocationInfo file_0 14 2 14 35
  def loc_3 : location_info := LocationInfo file_0 15 2 15 16
  def loc_4 : location_info := LocationInfo file_0 16 2 16 9
  def loc_5 : location_info := LocationInfo file_0 17 2 17 86
  def loc_6 : location_info := LocationInfo file_0 18 2 18 12
  def loc_7 : location_info := LocationInfo file_0 19 2 19 13
  def loc_8 : location_info := LocationInfo file_0 19 9 19 12
  def loc_9 : location_info := LocationInfo file_0 19 9 19 12
  def loc_10 : location_info := LocationInfo file_0 19 9 19 10
  def loc_11 : location_info := LocationInfo file_0 18 2 18 7
  def loc_12 : location_info := LocationInfo file_0 18 2 18 4
  def loc_13 : location_info := LocationInfo file_0 18 2 18 4
  def loc_14 : location_info := LocationInfo file_0 18 10 18 11
  def loc_15 : location_info := LocationInfo file_0 17 20 17 85
  def loc_16 : location_info := LocationInfo file_0 17 35 17 85
  def loc_17 : location_info := LocationInfo file_0 17 37 17 57
  def loc_18 : location_info := LocationInfo file_0 17 54 17 57
  def loc_19 : location_info := LocationInfo file_0 17 54 17 57
  def loc_20 : location_info := LocationInfo file_0 17 60 17 83
  def loc_23 : location_info := LocationInfo file_0 16 2 16 4
  def loc_24 : location_info := LocationInfo file_0 16 3 16 4
  def loc_25 : location_info := LocationInfo file_0 16 3 16 4
  def loc_26 : location_info := LocationInfo file_0 16 7 16 8
  def loc_27 : location_info := LocationInfo file_0 15 11 15 15
  def loc_28 : location_info := LocationInfo file_0 15 12 15 15
  def loc_29 : location_info := LocationInfo file_0 15 12 15 13
  def loc_33 : location_info := LocationInfo file_0 14 24 14 25
  def loc_34 : location_info := LocationInfo file_0 14 32 14 33

  /- Definition of struct [test]. -/
  def struct_test : struct_layout := {
    sl_members := [
      (some "a", it_layout i32),
      (some "b", it_layout i32)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [container_of_test]. -/
  def impl_container_of_test : function := {
    f_args := [
    ],
    f_local_vars := [
      ("b", void*),
      ("t", layout_of struct_test),
      ("pt", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "t" <-{ StructOp struct_test ([ IntOp i32 , IntOp i32 ]) }
          StructInit struct_test [
            ("a", (LocInfoE loc_33 (i2v 1 i32) : expr)) ,
            ("b", (LocInfoE loc_34 (i2v 2 i32) : expr))
          ] ;
        "b" <-{ PtrOp }
          LocInfoE loc_27 (&(LocInfoE loc_28 ((LocInfoE loc_29 ("t")) at{struct_test} "b"))) ;
        locinfo: loc_4 ;
        LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ("b"))) <-{ IntOp i32 }
          LocInfoE loc_26 (i2v 3 i32) ;
        "pt" <-{ PtrOp }
          LocInfoE loc_15 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_16 ((LocInfoE loc_17 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_18 (use{PtrOp} (LocInfoE loc_19 ("b")))))) at_neg_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_20 ((OffsetOf (struct_test) ("b"))))))) ;
        locinfo: loc_6 ;
        LocInfoE loc_11 ((LocInfoE loc_12 (!{PtrOp} (LocInfoE loc_13 ("pt")))) at{struct_test} "a") <-{ IntOp i32 }
          LocInfoE loc_14 (i2v 4 i32) ;
        locinfo: loc_7 ;
        Return (LocInfoE loc_8 (use{IntOp i32} (LocInfoE loc_9 ((LocInfoE loc_10 ("t")) at{struct_test} "a"))))
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.container_of.generated_code
