import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t05_main.generated_code
/- Generated from [tutorial/t05_main.c]. -/
section code
  def file_0 : String := "tutorial/t05_main.c"
  def loc_2 : location_info := LocationInfo file_0 23 4 23 18
  def loc_3 : location_info := LocationInfo file_0 24 4 24 33
  def loc_4 : location_info := LocationInfo file_0 25 4 25 32
  def loc_5 : location_info := LocationInfo file_0 27 4 27 11
  def loc_6 : location_info := LocationInfo file_0 28 4 28 13
  def loc_7 : location_info := LocationInfo file_0 28 11 28 12
  def loc_8 : location_info := LocationInfo file_0 27 4 27 8
  def loc_9 : location_info := LocationInfo file_0 27 4 27 8
  def loc_10 : location_info := LocationInfo file_0 25 4 25 17
  def loc_11 : location_info := LocationInfo file_0 25 4 25 17
  def loc_12 : location_info := LocationInfo file_0 25 18 25 30
  def loc_13 : location_info := LocationInfo file_0 25 19 25 30
  def loc_14 : location_info := LocationInfo file_0 24 4 24 9
  def loc_15 : location_info := LocationInfo file_0 24 4 24 9
  def loc_16 : location_info := LocationInfo file_0 24 10 24 15
  def loc_17 : location_info := LocationInfo file_0 24 17 24 31
  def loc_18 : location_info := LocationInfo file_0 24 17 24 31
  def loc_19 : location_info := LocationInfo file_0 23 4 23 15
  def loc_20 : location_info := LocationInfo file_0 23 4 23 15
  def loc_23 : location_info := LocationInfo file_0 34 4 34 29
  def loc_24 : location_info := LocationInfo file_0 36 4 36 11
  def loc_25 : location_info := LocationInfo file_0 37 4 37 13
  def loc_26 : location_info := LocationInfo file_0 37 11 37 12
  def loc_27 : location_info := LocationInfo file_0 36 4 36 8
  def loc_28 : location_info := LocationInfo file_0 36 4 36 8
  def loc_29 : location_info := LocationInfo file_0 34 4 34 14
  def loc_30 : location_info := LocationInfo file_0 34 4 34 14
  def loc_31 : location_info := LocationInfo file_0 34 15 34 27
  def loc_32 : location_info := LocationInfo file_0 34 16 34 27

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

  /- Definition of struct [spinlock]. -/
  def struct_spinlock : struct_layout := {
    sl_members := [
      (some "lock", bool_layout)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [alloc_entry]. -/
  def struct_alloc_entry : struct_layout := {
    sl_members := [
      (some "size", it_layout size_t),
      (some "next", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [alloc_state]. -/
  def struct_alloc_state : struct_layout := {
    sl_members := [
      (some "lock", layout_of struct_spinlock),
      (none, Layout 7 0),
      (some "data", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [main]. -/
  def impl_main (global_allocator_data global_initialized global_init_talloc global_latch_release global_test global_tfree : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        expr: (LocInfoE loc_2 (Call (LocInfoE loc_20 (global_init_talloc)) [  ])) ;
        locinfo: loc_3 ;
        expr: (LocInfoE loc_3 (Call (LocInfoE loc_15 (global_tfree)) [ LocInfoE loc_16 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_16 (i2v 10000 i32))) ,
        LocInfoE loc_17 (&(LocInfoE loc_18 (global_allocator_data))) ])) ;
        locinfo: loc_4 ;
        expr: (LocInfoE loc_4 (Call (LocInfoE loc_11 (global_latch_release)) [ LocInfoE loc_12 (&(LocInfoE loc_13 (global_initialized))) ])) ;
        locinfo: loc_5 ;
        expr: (LocInfoE loc_5 (Call (LocInfoE loc_9 (global_test)) [  ])) ;
        locinfo: loc_6 ;
        Return (LocInfoE loc_7 (i2v 0 i32))
      ]> ∅
    )
  }

  /- Definition of function [main2]. -/
  def impl_main2 (global_initialized global_latch_wait global_test : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_23 ;
        expr: (LocInfoE loc_23 (Call (LocInfoE loc_30 (global_latch_wait)) [ LocInfoE loc_31 (&(LocInfoE loc_32 (global_initialized))) ])) ;
        locinfo: loc_24 ;
        expr: (LocInfoE loc_24 (Call (LocInfoE loc_28 (global_test)) [  ])) ;
        locinfo: loc_25 ;
        Return (LocInfoE loc_26 (i2v 0 i32))
      ]> ∅
    )
  }
end code
end RefinedCExamples.tutorial.t05_main.generated_code
