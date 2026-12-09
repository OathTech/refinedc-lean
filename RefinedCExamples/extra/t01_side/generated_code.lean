import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.extra.t01_side.generated_code
/- Generated from [extra/t01_side.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "extra/t01_side.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 21 4 25 5
  def loc_12 : location_info := LocationInfo file_1 21 15 23 5
  def loc_13 : location_info := LocationInfo file_1 22 8 22 17
  def loc_14 : location_info := LocationInfo file_1 22 15 22 16
  def loc_15 : location_info := LocationInfo file_1 22 15 22 16
  def loc_16 : location_info := LocationInfo file_1 23 11 25 5
  def loc_17 : location_info := LocationInfo file_1 24 8 24 17
  def loc_18 : location_info := LocationInfo file_1 24 15 24 16
  def loc_19 : location_info := LocationInfo file_1 24 15 24 16
  def loc_20 : location_info := LocationInfo file_1 21 8 21 13
  def loc_21 : location_info := LocationInfo file_1 21 8 21 9
  def loc_22 : location_info := LocationInfo file_1 21 8 21 9
  def loc_23 : location_info := LocationInfo file_1 21 12 21 13
  def loc_24 : location_info := LocationInfo file_1 21 12 21 13
  def loc_27 : location_info := LocationInfo file_1 33 4 37 5
  def loc_28 : location_info := LocationInfo file_1 33 15 35 5
  def loc_29 : location_info := LocationInfo file_1 34 8 34 17
  def loc_30 : location_info := LocationInfo file_1 34 15 34 16
  def loc_31 : location_info := LocationInfo file_1 34 15 34 16
  def loc_32 : location_info := LocationInfo file_1 35 11 37 5
  def loc_33 : location_info := LocationInfo file_1 36 8 36 17
  def loc_34 : location_info := LocationInfo file_1 36 15 36 16
  def loc_35 : location_info := LocationInfo file_1 36 15 36 16
  def loc_36 : location_info := LocationInfo file_1 33 8 33 13
  def loc_37 : location_info := LocationInfo file_1 33 8 33 9
  def loc_38 : location_info := LocationInfo file_1 33 8 33 9
  def loc_39 : location_info := LocationInfo file_1 33 12 33 13
  def loc_40 : location_info := LocationInfo file_1 33 12 33 13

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

  /- Definition of function [pick_smaller]. -/
  def impl_pick_smaller : function := {
    f_args := [
      ("a", it_layout i32),
      ("b", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_20 ;
        if{IntOp i32, none}: LocInfoE loc_20 ((LocInfoE loc_21 (use{IntOp i32} (LocInfoE loc_22 ("a")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_23 (use{IntOp i32} (LocInfoE loc_24 ("b")))))
        then
        locinfo: loc_13 ;
          Goto "#1"
        else
        locinfo: loc_17 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_13 ;
        Return (LocInfoE loc_14 (use{IntOp i32} (LocInfoE loc_15 ("a"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_17 ;
        Return (LocInfoE loc_18 (use{IntOp i32} (LocInfoE loc_19 ("b"))))
      ]> ∅))
    )
  }

  /- Definition of function [first_below]. -/
  def impl_first_below : function := {
    f_args := [
      ("a", it_layout i32),
      ("b", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_36 ;
        if{IntOp i32, none}: LocInfoE loc_36 ((LocInfoE loc_37 (use{IntOp i32} (LocInfoE loc_38 ("a")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_39 (use{IntOp i32} (LocInfoE loc_40 ("b")))))
        then
        locinfo: loc_29 ;
          Goto "#1"
        else
        locinfo: loc_33 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_29 ;
        Return (LocInfoE loc_30 (use{IntOp i32} (LocInfoE loc_31 ("a"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_33 ;
        Return (LocInfoE loc_34 (use{IntOp i32} (LocInfoE loc_35 ("b"))))
      ]> ∅))
    )
  }
end code
end RefinedCExamples.extra.t01_side.generated_code
