import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.latch.generated_code
/- Generated from [examples/latch.c]. -/
section code
  def file_0 : String := "examples/latch.c"
  def loc_2 : location_info := LocationInfo file_0 7 2 7 94
  def loc_3 : location_info := LocationInfo file_0 7 92 7 94
  def loc_4 : location_info := LocationInfo file_0 7 8 7 90
  def loc_5 : location_info := LocationInfo file_0 7 8 7 78
  def loc_6 : location_info := LocationInfo file_0 7 8 7 38
  def loc_7 : location_info := LocationInfo file_0 7 39 7 55
  def loc_8 : location_info := LocationInfo file_0 7 40 7 55
  def loc_9 : location_info := LocationInfo file_0 7 40 7 45
  def loc_10 : location_info := LocationInfo file_0 7 40 7 45
  def loc_11 : location_info := LocationInfo file_0 7 82 7 90
  def loc_12 : location_info := LocationInfo file_0 7 89 7 90
  def loc_15 : location_info := LocationInfo file_0 11 2 11 77
  def loc_16 : location_info := LocationInfo file_0 11 2 11 33
  def loc_17 : location_info := LocationInfo file_0 11 34 11 50
  def loc_18 : location_info := LocationInfo file_0 11 35 11 50
  def loc_19 : location_info := LocationInfo file_0 11 35 11 40
  def loc_20 : location_info := LocationInfo file_0 11 35 11 40
  def loc_21 : location_info := LocationInfo file_0 11 52 11 53

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [atomic_flag]. -/
  def struct_atomic_flag : struct_layout := {
    sl_members := [
      (some "_Value", bool_layout)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [latch]. -/
  def struct_latch : struct_layout := {
    sl_members := [
      (some "released", bool_layout)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [latch_wait]. -/
  def impl_latch_wait : function := {
    f_args := [
      ("latch", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_4 ;
        if{IntOp i32, none}: LocInfoE loc_4 ((LocInfoE loc_5 (UnOp (CastOp <| IntOp i32) (BoolOp) (LocInfoE loc_5 (use{BoolOp, ScOrd} (LocInfoE loc_8 ((LocInfoE loc_9 (!{PtrOp} (LocInfoE loc_10 ("latch")))) at{struct_latch} "released")))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_11 (UnOp (CastOp <| IntOp i32) (BoolOp) (LocInfoE loc_11 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_12 (i2v 0 i32)))))))
        then
        locinfo: loc_2 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_2 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        Return (VOID)
      ]> ∅)))
    )
  }

  /- Definition of function [latch_release]. -/
  def impl_latch_release : function := {
    f_args := [
      ("latch", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_15 ;
        LocInfoE loc_18 ((LocInfoE loc_19 (!{PtrOp} (LocInfoE loc_20 ("latch")))) at{struct_latch} "released") <-{ BoolOp, ScOrd }
          LocInfoE loc_21 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_21 (i2v 1 i32))) ;
        Return (VOID)
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.latch.generated_code
