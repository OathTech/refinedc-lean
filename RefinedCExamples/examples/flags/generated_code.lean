import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.flags.generated_code
/- Generated from [examples/flags.c]. -/
section code
  def file_0 : String := "examples/flags.c"
  def loc_2 : location_info := LocationInfo file_0 37 2 37 21
  def loc_3 : location_info := LocationInfo file_0 38 2 38 41
  def loc_4 : location_info := LocationInfo file_0 39 2 39 41
  def loc_5 : location_info := LocationInfo file_0 40 2 40 11
  def loc_6 : location_info := LocationInfo file_0 40 9 40 10
  def loc_7 : location_info := LocationInfo file_0 40 9 40 10
  def loc_8 : location_info := LocationInfo file_0 39 31 39 41
  def loc_9 : location_info := LocationInfo file_0 39 31 39 32
  def loc_10 : location_info := LocationInfo file_0 39 31 39 41
  def loc_11 : location_info := LocationInfo file_0 39 31 39 41
  def loc_12 : location_info := LocationInfo file_0 39 31 39 32
  def loc_13 : location_info := LocationInfo file_0 39 36 39 40
  def loc_14 : location_info := LocationInfo file_0 39 36 39 40
  def loc_15 : location_info := LocationInfo file_0 39 2 39 41
  def loc_16 : location_info := LocationInfo file_0 39 5 39 29
  def loc_17 : location_info := LocationInfo file_0 39 6 39 24
  def loc_18 : location_info := LocationInfo file_0 39 7 39 16
  def loc_19 : location_info := LocationInfo file_0 39 7 39 16
  def loc_20 : location_info := LocationInfo file_0 39 7 39 10
  def loc_21 : location_info := LocationInfo file_0 39 20 39 23
  def loc_22 : location_info := LocationInfo file_0 39 27 39 28
  def loc_23 : location_info := LocationInfo file_0 38 31 38 41
  def loc_24 : location_info := LocationInfo file_0 38 31 38 32
  def loc_25 : location_info := LocationInfo file_0 38 31 38 41
  def loc_26 : location_info := LocationInfo file_0 38 31 38 41
  def loc_27 : location_info := LocationInfo file_0 38 31 38 32
  def loc_28 : location_info := LocationInfo file_0 38 36 38 40
  def loc_29 : location_info := LocationInfo file_0 38 36 38 40
  def loc_30 : location_info := LocationInfo file_0 38 2 38 41
  def loc_31 : location_info := LocationInfo file_0 38 5 38 29
  def loc_32 : location_info := LocationInfo file_0 38 6 38 24
  def loc_33 : location_info := LocationInfo file_0 38 7 38 16
  def loc_34 : location_info := LocationInfo file_0 38 7 38 16
  def loc_35 : location_info := LocationInfo file_0 38 7 38 10
  def loc_36 : location_info := LocationInfo file_0 38 20 38 23
  def loc_37 : location_info := LocationInfo file_0 38 27 38 28
  def loc_38 : location_info := LocationInfo file_0 37 19 37 20

  /- Definition of struct [flags]. -/
  def struct_flags : struct_layout := {
    sl_members := [
      (some "flags", it_layout u8)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [sum]. -/
  def impl_sum : function := {
    f_args := [
      ("f", layout_of struct_flags),
      ("arg1", it_layout u32),
      ("arg2", it_layout u32)
    ],
    f_local_vars := [
      ("r", it_layout u32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "r" <-{ IntOp u32 }
          LocInfoE loc_38 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_38 (i2v 0 i32))) ;
        locinfo: loc_31 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_31 ((LocInfoE loc_32 ((LocInfoE loc_33 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_33 (use{IntOp u8} (LocInfoE loc_34 ((LocInfoE loc_35 ("f")) at{struct_flags} "flags")))))) >>{IntOp i32, IntOp i32} (LocInfoE loc_36 (i2v 0 i32)))) &{IntOp i32, IntOp i32} (LocInfoE loc_37 (i2v 1 i32)))
        then
        locinfo: loc_23 ;
          Goto "#5"
        else
        locinfo: loc_16 ;
          Goto "#6"
      ]> (
      <[ "#1" :=
        locinfo: loc_16 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_16 ((LocInfoE loc_17 ((LocInfoE loc_18 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_18 (use{IntOp u8} (LocInfoE loc_19 ((LocInfoE loc_20 ("f")) at{struct_flags} "flags")))))) >>{IntOp i32, IntOp i32} (LocInfoE loc_21 (i2v 1 i32)))) &{IntOp i32, IntOp i32} (LocInfoE loc_22 (i2v 1 i32)))
        then
        locinfo: loc_8 ;
          Goto "#3"
        else
        locinfo: loc_5 ;
          Goto "#4"
      ]> (
      <[ "#2" :=
        locinfo: loc_5 ;
        Return (LocInfoE loc_6 (use{IntOp u32} (LocInfoE loc_7 ("r"))))
      ]> (
      <[ "#3" :=
        locinfo: loc_8 ;
        LocInfoE loc_9 ("r") <-{ IntOp u32 }
          LocInfoE loc_10 ((LocInfoE loc_11 (use{IntOp u32} (LocInfoE loc_12 ("r")))) +{IntOp u32, IntOp u32} (LocInfoE loc_13 (use{IntOp u32} (LocInfoE loc_14 ("arg2"))))) ;
        locinfo: loc_5 ;
        Goto "#2"
      ]> (
      <[ "#4" :=
        locinfo: loc_5 ;
        Goto "#2"
      ]> (
      <[ "#5" :=
        locinfo: loc_23 ;
        LocInfoE loc_24 ("r") <-{ IntOp u32 }
          LocInfoE loc_25 ((LocInfoE loc_26 (use{IntOp u32} (LocInfoE loc_27 ("r")))) +{IntOp u32, IntOp u32} (LocInfoE loc_28 (use{IntOp u32} (LocInfoE loc_29 ("arg1"))))) ;
        locinfo: loc_16 ;
        Goto "#1"
      ]> (
      <[ "#6" :=
        locinfo: loc_16 ;
        Goto "#1"
      ]> ∅))))))
    )
  }
end code
end RefinedCExamples.examples.flags.generated_code
