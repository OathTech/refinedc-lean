import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.paper_example_2_2.generated_code
/- Generated from [examples/paper_example_2_2.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/paper_example_2_2.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 43 2 43 23
  def loc_12 : location_info := LocationInfo file_1 49 2 52 3
  def loc_13 : location_info := LocationInfo file_1 53 2 53 24
  def loc_14 : location_info := LocationInfo file_1 54 2 54 19
  def loc_15 : location_info := LocationInfo file_1 54 20 54 39
  def loc_16 : location_info := LocationInfo file_1 55 2 55 15
  def loc_17 : location_info := LocationInfo file_1 55 2 55 6
  def loc_18 : location_info := LocationInfo file_1 55 3 55 6
  def loc_19 : location_info := LocationInfo file_1 55 3 55 6
  def loc_20 : location_info := LocationInfo file_1 55 9 55 14
  def loc_21 : location_info := LocationInfo file_1 55 9 55 14
  def loc_22 : location_info := LocationInfo file_1 54 20 54 31
  def loc_23 : location_info := LocationInfo file_1 54 20 54 25
  def loc_24 : location_info := LocationInfo file_1 54 20 54 25
  def loc_25 : location_info := LocationInfo file_1 54 34 54 38
  def loc_26 : location_info := LocationInfo file_1 54 34 54 38
  def loc_27 : location_info := LocationInfo file_1 54 35 54 38
  def loc_28 : location_info := LocationInfo file_1 54 35 54 38
  def loc_29 : location_info := LocationInfo file_1 54 2 54 13
  def loc_30 : location_info := LocationInfo file_1 54 2 54 7
  def loc_31 : location_info := LocationInfo file_1 54 2 54 7
  def loc_32 : location_info := LocationInfo file_1 54 16 54 18
  def loc_33 : location_info := LocationInfo file_1 54 16 54 18
  def loc_34 : location_info := LocationInfo file_1 53 19 53 23
  def loc_35 : location_info := LocationInfo file_1 53 19 53 23
  def loc_38 : location_info := LocationInfo file_1 49 32 52 3
  def loc_39 : location_info := LocationInfo file_1 50 4 50 33
  def loc_40 : location_info := LocationInfo file_1 51 4 51 24
  def loc_41 : location_info := LocationInfo file_1 51 4 51 7
  def loc_42 : location_info := LocationInfo file_1 51 10 51 23
  def loc_43 : location_info := LocationInfo file_1 51 11 51 23
  def loc_44 : location_info := LocationInfo file_1 51 11 51 17
  def loc_45 : location_info := LocationInfo file_1 51 11 51 17
  def loc_46 : location_info := LocationInfo file_1 51 13 51 16
  def loc_47 : location_info := LocationInfo file_1 51 13 51 16
  def loc_48 : location_info := LocationInfo file_1 50 27 50 33
  def loc_49 : location_info := LocationInfo file_1 50 4 50 33
  def loc_50 : location_info := LocationInfo file_1 50 7 50 25
  def loc_51 : location_info := LocationInfo file_1 50 7 50 9
  def loc_52 : location_info := LocationInfo file_1 50 7 50 9
  def loc_53 : location_info := LocationInfo file_1 50 13 50 25
  def loc_54 : location_info := LocationInfo file_1 50 13 50 25
  def loc_55 : location_info := LocationInfo file_1 50 13 50 19
  def loc_56 : location_info := LocationInfo file_1 50 13 50 19
  def loc_57 : location_info := LocationInfo file_1 50 15 50 18
  def loc_58 : location_info := LocationInfo file_1 50 15 50 18
  def loc_59 : location_info := LocationInfo file_1 49 8 49 30
  def loc_60 : location_info := LocationInfo file_1 49 8 49 12
  def loc_61 : location_info := LocationInfo file_1 49 8 49 12
  def loc_62 : location_info := LocationInfo file_1 49 9 49 12
  def loc_63 : location_info := LocationInfo file_1 49 9 49 12
  def loc_64 : location_info := LocationInfo file_1 49 16 49 30
  def loc_65 : location_info := LocationInfo file_1 43 18 43 22
  def loc_66 : location_info := LocationInfo file_1 43 18 43 22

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

  /- Definition of struct [spinlock]. -/
  def struct_spinlock : struct_layout := {
    sl_members := [
      (some "lock", bool_layout)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [chunk]. -/
  def struct_chunk : struct_layout := {
    sl_members := [
      (some "size", it_layout size_t),
      (some "next", void*)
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

  /- Definition of function [free]. -/
  def impl_free : function := {
    f_args := [
      ("list", void*),
      ("data", void*),
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
      ("cur", void*),
      ("entry", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_65 (use{PtrOp} (LocInfoE loc_66 ("list"))) ;
        locinfo: loc_12 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_59 ;
        if{IntOp i32, none}: LocInfoE loc_59 ((LocInfoE loc_60 (use{PtrOp} (LocInfoE loc_62 (!{PtrOp} (LocInfoE loc_63 ("cur")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_64 (NULL)))
        then
        locinfo: loc_50 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_50 ;
        if{IntOp i32, some "#4"}: LocInfoE loc_50 ((LocInfoE loc_51 (use{IntOp size_t} (LocInfoE loc_52 ("sz")))) ≤{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_53 (use{IntOp size_t} (LocInfoE loc_54 ((LocInfoE loc_55 (!{PtrOp} (LocInfoE loc_57 (!{PtrOp} (LocInfoE loc_58 ("cur")))))) at{struct_chunk} "size")))))
        then
        Goto "#5"
        else
        locinfo: loc_40 ;
          Goto "#6"
      ]> (
      <[ "#3" :=
        "entry" <-{ PtrOp }
          LocInfoE loc_34 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_34 (use{PtrOp} (LocInfoE loc_35 ("data"))))) ;
        locinfo: loc_14 ;
        LocInfoE loc_29 ((LocInfoE loc_30 (!{PtrOp} (LocInfoE loc_31 ("entry")))) at{struct_chunk} "size") <-{ IntOp size_t }
          LocInfoE loc_32 (use{IntOp size_t} (LocInfoE loc_33 ("sz"))) ;
        locinfo: loc_15 ;
        LocInfoE loc_22 ((LocInfoE loc_23 (!{PtrOp} (LocInfoE loc_24 ("entry")))) at{struct_chunk} "next") <-{ PtrOp }
          LocInfoE loc_25 (use{PtrOp} (LocInfoE loc_27 (!{PtrOp} (LocInfoE loc_28 ("cur"))))) ;
        locinfo: loc_16 ;
        LocInfoE loc_18 (!{PtrOp} (LocInfoE loc_19 ("cur"))) <-{ PtrOp }
          LocInfoE loc_20 (use{PtrOp} (LocInfoE loc_21 ("entry"))) ;
        Return (VOID)
      ]> (
      <[ "#4" :=
        locinfo: loc_40 ;
        LocInfoE loc_41 ("cur") <-{ PtrOp }
          LocInfoE loc_42 (&(LocInfoE loc_43 ((LocInfoE loc_44 (!{PtrOp} (LocInfoE loc_46 (!{PtrOp} (LocInfoE loc_47 ("cur")))))) at{struct_chunk} "next"))) ;
        locinfo: loc_12 ;
        Goto "#1"
      ]> (
      <[ "#5" :=
        Goto "#3"
      ]> (
      <[ "#6" :=
        locinfo: loc_40 ;
        Goto "#4"
      ]> ∅))))))
    )
  }
end code
end RefinedCExamples.examples.paper_example_2_2.generated_code
