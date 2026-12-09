import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace ExampleProject.src.array_compare_without_owner.generated_code
/- Generated from [src/array_compare_without_owner.c]. -/
section code
  def file_0 : String := "src/array_compare_without_owner.c"
  def loc_2 : location_info := LocationInfo file_0 7 4 7 18
  def loc_3 : location_info := LocationInfo file_0 7 11 7 17
  def loc_4 : location_info := LocationInfo file_0 7 11 7 12
  def loc_5 : location_info := LocationInfo file_0 7 11 7 12
  def loc_6 : location_info := LocationInfo file_0 7 16 7 17
  def loc_7 : location_info := LocationInfo file_0 7 16 7 17

  /- Definition of function [without_owner]. -/
  def impl_without_owner : function := {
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
end code
end ExampleProject.src.array_compare_without_owner.generated_code
