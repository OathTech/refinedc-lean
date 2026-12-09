import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace ExampleProject.src.array_pointer_compare.generated_code
/- Generated from [src/array_pointer_compare.c]. -/
section code
  def file_0 : String := "src/array_pointer_compare.c"
  def loc_2 : location_info := LocationInfo file_0 9 4 9 18
  def loc_3 : location_info := LocationInfo file_0 9 11 9 17
  def loc_4 : location_info := LocationInfo file_0 9 11 9 12
  def loc_5 : location_info := LocationInfo file_0 9 11 9 12
  def loc_6 : location_info := LocationInfo file_0 9 16 9 17
  def loc_7 : location_info := LocationInfo file_0 9 16 9 17
  def loc_10 : location_info := LocationInfo file_0 19 4 19 18
  def loc_11 : location_info := LocationInfo file_0 19 11 19 17
  def loc_12 : location_info := LocationInfo file_0 19 11 19 12
  def loc_13 : location_info := LocationInfo file_0 19 11 19 12
  def loc_14 : location_info := LocationInfo file_0 19 16 19 17
  def loc_15 : location_info := LocationInfo file_0 19 16 19 17

  /- Definition of function [byte_offsets_differ]. -/
  def impl_byte_offsets_differ : function := {
    f_args := [
      ("p", void*),
      ("q", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 ((LocInfoE loc_4 (use{PtrOp} (LocInfoE loc_5 ("p")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_6 (use{PtrOp} (LocInfoE loc_7 ("q"))))))
      ]> ∅
    )
  }

  /- Definition of function [int_offsets_equal]. -/
  def impl_int_offsets_equal : function := {
    f_args := [
      ("p", void*),
      ("q", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_10 ;
        Return (LocInfoE loc_11 ((LocInfoE loc_12 (use{PtrOp} (LocInfoE loc_13 ("p")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_14 (use{PtrOp} (LocInfoE loc_15 ("q"))))))
      ]> ∅
    )
  }
end code
end ExampleProject.src.array_pointer_compare.generated_code
