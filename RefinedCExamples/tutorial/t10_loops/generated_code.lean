import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t10_loops.generated_code
/- Generated from [tutorial/t10_loops.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "tutorial/t10_loops.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 10 2 10 8
  def loc_12 : location_info := LocationInfo file_1 11 2 11 18
  def loc_13 : location_info := LocationInfo file_1 14 2 14 18
  def loc_14 : location_info := LocationInfo file_1 17 2 17 18
  def loc_15 : location_info := LocationInfo file_1 17 16 17 18
  def loc_16 : location_info := LocationInfo file_1 17 8 17 14
  def loc_17 : location_info := LocationInfo file_1 17 8 17 9
  def loc_18 : location_info := LocationInfo file_1 17 8 17 9
  def loc_19 : location_info := LocationInfo file_1 17 13 17 14
  def loc_20 : location_info := LocationInfo file_1 14 16 14 18
  def loc_21 : location_info := LocationInfo file_1 14 8 14 14
  def loc_22 : location_info := LocationInfo file_1 14 8 14 9
  def loc_23 : location_info := LocationInfo file_1 14 8 14 9
  def loc_24 : location_info := LocationInfo file_1 14 13 14 14
  def loc_25 : location_info := LocationInfo file_1 11 16 11 18
  def loc_26 : location_info := LocationInfo file_1 11 8 11 14
  def loc_27 : location_info := LocationInfo file_1 11 8 11 9
  def loc_28 : location_info := LocationInfo file_1 11 8 11 9
  def loc_29 : location_info := LocationInfo file_1 11 13 11 14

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

  /- Definition of function [loop_without_annot]. -/
  def impl_loop_without_annot : function := {
    f_args := [
      ("a", it_layout i32),
      ("b", it_layout i32),
      ("c", it_layout i32)
    ],
    f_local_vars := [
      ("z", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_12 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_26 ;
        if{IntOp i32, none}: LocInfoE loc_26 ((LocInfoE loc_27 (use{IntOp i32} (LocInfoE loc_28 ("a")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_29 (i2v 1 i32)))
        then
        locinfo: loc_12 ;
          Goto "#2"
        else
        locinfo: loc_13 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_12 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_13 ;
        Goto "#4"
      ]> (
      <[ "#4" :=
        locinfo: loc_21 ;
        if{IntOp i32, none}: LocInfoE loc_21 ((LocInfoE loc_22 (use{IntOp i32} (LocInfoE loc_23 ("b")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_24 (i2v 1 i32)))
        then
        locinfo: loc_13 ;
          Goto "#5"
        else
        locinfo: loc_14 ;
          Goto "#6"
      ]> (
      <[ "#5" :=
        locinfo: loc_13 ;
        Goto "#4"
      ]> (
      <[ "#6" :=
        locinfo: loc_14 ;
        Goto "#7"
      ]> (
      <[ "#7" :=
        locinfo: loc_16 ;
        if{IntOp i32, none}: LocInfoE loc_16 ((LocInfoE loc_17 (use{IntOp i32} (LocInfoE loc_18 ("c")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_19 (i2v 1 i32)))
        then
        locinfo: loc_14 ;
          Goto "#8"
        else
        Goto "#9"
      ]> (
      <[ "#8" :=
        locinfo: loc_14 ;
        Goto "#7"
      ]> (
      <[ "#9" :=
        Return (VOID)
      ]> ∅)))))))))
    )
  }
end code
end RefinedCExamples.tutorial.t10_loops.generated_code
