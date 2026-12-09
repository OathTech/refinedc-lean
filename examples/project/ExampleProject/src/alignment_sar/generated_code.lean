import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace ExampleProject.src.alignment_sar.generated_code
/- Generated from [src/alignment_sar.c]. -/
section code
  def file_0 : String := "src/alignment_sar.c"
  def loc_2 : location_info := LocationInfo file_0 11 24 11 38
  def loc_3 : location_info := LocationInfo file_0 11 31 11 37
  def loc_4 : location_info := LocationInfo file_0 11 31 11 32
  def loc_5 : location_info := LocationInfo file_0 11 31 11 32
  def loc_6 : location_info := LocationInfo file_0 11 36 11 37
  def loc_7 : location_info := LocationInfo file_0 11 36 11 37

  /- Definition of function [sar]. -/
  def impl_sar : function := {
    f_args := [
      ("x", it_layout i32),
      ("k", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 ((LocInfoE loc_4 (use{IntOp i32} (LocInfoE loc_5 ("x")))) >>{IntOp i32, IntOp i32} (LocInfoE loc_6 (use{IntOp i32} (LocInfoE loc_7 ("k"))))))
      ]> ∅
    )
  }
end code
end ExampleProject.src.alignment_sar.generated_code
