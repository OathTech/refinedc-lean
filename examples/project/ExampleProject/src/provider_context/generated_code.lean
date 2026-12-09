import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace ExampleProject.src.provider_context.generated_code
/- Generated from [src/provider_context.c]. -/
section code
  def file_0 : String := "src/provider_context.c"
  def loc_2 : location_info := LocationInfo file_0 21 32 21 43
  def loc_3 : location_info := LocationInfo file_0 21 32 21 39
  def loc_4 : location_info := LocationInfo file_0 21 32 21 39
  def loc_5 : location_info := LocationInfo file_0 21 40 21 41
  def loc_6 : location_info := LocationInfo file_0 21 40 21 41
  def loc_9 : location_info := LocationInfo file_0 24 17 24 26
  def loc_10 : location_info := LocationInfo file_0 24 24 24 25

  /- Definition of struct [buffer_box]. -/
  def struct_buffer_box : struct_layout := {
    sl_members := [
      (some "p", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [visit]. -/
  def impl_visit (global_inspect : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        expr: (LocInfoE loc_2 (Call (LocInfoE loc_4 (global_inspect)) [ LocInfoE loc_5 (use{PtrOp} (LocInfoE loc_6 ("p"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [idle]. -/
  def impl_idle : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_9 ;
        Return (LocInfoE loc_10 (i2v 0 i32))
      ]> ∅
    )
  }
end code
end ExampleProject.src.provider_context.generated_code
