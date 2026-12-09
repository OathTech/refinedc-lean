import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.shift.generated_code
/- Generated from [examples/shift.c]. -/
section code
  def file_0 : String := "examples/shift.c"
  def loc_2 : location_info := LocationInfo file_0 13 2 13 16
  def loc_3 : location_info := LocationInfo file_0 13 9 13 15
  def loc_4 : location_info := LocationInfo file_0 13 9 13 10
  def loc_5 : location_info := LocationInfo file_0 13 9 13 10
  def loc_6 : location_info := LocationInfo file_0 13 14 13 15
  def loc_9 : location_info := LocationInfo file_0 21 2 21 16
  def loc_10 : location_info := LocationInfo file_0 21 9 21 15
  def loc_11 : location_info := LocationInfo file_0 21 9 21 10
  def loc_12 : location_info := LocationInfo file_0 21 9 21 10
  def loc_13 : location_info := LocationInfo file_0 21 14 21 15

  /- Definition of function [times_two]. -/
  def impl_times_two : function := {
    f_args := [
      ("x", it_layout u32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 ((LocInfoE loc_4 (use{IntOp u32} (LocInfoE loc_5 ("x")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_6 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_6 (i2v 1 i32))))))
      ]> ∅
    )
  }

  /- Definition of function [div_two]. -/
  def impl_div_two : function := {
    f_args := [
      ("x", it_layout u32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_9 ;
        Return (LocInfoE loc_10 ((LocInfoE loc_11 (use{IntOp u32} (LocInfoE loc_12 ("x")))) >>{IntOp u32, IntOp u32} (LocInfoE loc_13 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_13 (i2v 1 i32))))))
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.shift.generated_code
