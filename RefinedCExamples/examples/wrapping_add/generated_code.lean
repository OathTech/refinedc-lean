import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
import RefinedCExamples.examples.wrapping_add.wrapping_def
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

open RefinedCExamples.examples.wrapping_add.wrapping_def
namespace RefinedCExamples.examples.wrapping_add.generated_code
/- Generated from [examples/wrapping_add.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/wrapping_add.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 22 2 22 144
  def loc_12 : location_info := LocationInfo file_1 22 9 22 143
  def loc_13 : location_info := LocationInfo file_1 22 95 22 102
  def loc_14 : location_info := LocationInfo file_1 22 96 22 97
  def loc_15 : location_info := LocationInfo file_1 22 96 22 97
  def loc_16 : location_info := LocationInfo file_1 22 100 22 101
  def loc_17 : location_info := LocationInfo file_1 22 100 22 101
  def loc_18 : location_info := LocationInfo file_1 22 84 22 85
  def loc_19 : location_info := LocationInfo file_1 22 84 22 85
  def loc_20 : location_info := LocationInfo file_1 22 125 22 142
  def loc_21 : location_info := LocationInfo file_1 22 126 22 129
  def loc_22 : location_info := LocationInfo file_1 22 126 22 129
  def loc_23 : location_info := LocationInfo file_1 22 132 22 141
  def loc_24 : location_info := LocationInfo file_1 22 134 22 135
  def loc_25 : location_info := LocationInfo file_1 22 134 22 135
  def loc_26 : location_info := LocationInfo file_1 22 138 22 139
  def loc_27 : location_info := LocationInfo file_1 22 138 22 139

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [copy_alloc_id]. -/
  def impl_copy_alloc_id : function := {
    f_args := [
      ("to", it_layout uintptr_t),
      ("from", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 (CopyAllocId (IntOp uintptr_t) (LocInfoE loc_5 (use{IntOp uintptr_t} (LocInfoE loc_6 ("to")))) (LocInfoE loc_7 (use{PtrOp} (LocInfoE loc_8 ("from"))))))
      ]> ∅
    )
  }

  /- Definition of function [wrapping_add]. -/
  def impl_wrapping_add : function := {
    f_args := [
      ("a", it_layout size_t),
      ("b", it_layout size_t),
      ("c", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (LocInfoE loc_12 (RefinedC.Caesium.CheckedMacroE (WrappingAdd size_t size_t) [
                                   (LocInfoE loc_18 (use{IntOp size_t} (LocInfoE loc_19 ("a"))) : expr) ,
                                   (LocInfoE loc_13 ((LocInfoE loc_14 (use{IntOp size_t} (LocInfoE loc_15 ("b")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_16 (use{IntOp size_t} (LocInfoE loc_17 ("c"))))) : expr)
                                 ] (LocInfoE loc_20 ((LocInfoE loc_21 (use{IntOp size_t} (LocInfoE loc_22 ("a")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_23 ((LocInfoE loc_24 (use{IntOp size_t} (LocInfoE loc_25 ("b")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_26 (use{IntOp size_t} (LocInfoE loc_27 ("c"))))))) : expr) rfl))
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.wrapping_add.generated_code
