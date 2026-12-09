import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.simple_union.generated_code
/- Generated from [examples/simple_union.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/simple_union.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 55 4 55 25
  def loc_12 : location_info := LocationInfo file_1 56 4 56 25
  def loc_13 : location_info := LocationInfo file_1 56 4 56 20
  def loc_14 : location_info := LocationInfo file_1 56 4 56 14
  def loc_15 : location_info := LocationInfo file_1 56 4 56 8
  def loc_16 : location_info := LocationInfo file_1 56 4 56 5
  def loc_17 : location_info := LocationInfo file_1 56 4 56 5
  def loc_18 : location_info := LocationInfo file_1 56 23 56 24
  def loc_19 : location_info := LocationInfo file_1 55 4 55 10
  def loc_20 : location_info := LocationInfo file_1 55 4 55 5
  def loc_21 : location_info := LocationInfo file_1 55 4 55 5
  def loc_22 : location_info := LocationInfo file_1 55 13 55 24
  def loc_23 : location_info := LocationInfo file_1 55 22 55 23
  def loc_26 : location_info := LocationInfo file_1 63 4 63 25
  def loc_27 : location_info := LocationInfo file_1 64 4 64 25
  def loc_28 : location_info := LocationInfo file_1 65 4 65 27
  def loc_29 : location_info := LocationInfo file_1 65 4 65 20
  def loc_30 : location_info := LocationInfo file_1 65 4 65 14
  def loc_31 : location_info := LocationInfo file_1 65 4 65 8
  def loc_32 : location_info := LocationInfo file_1 65 4 65 5
  def loc_33 : location_info := LocationInfo file_1 65 4 65 5
  def loc_34 : location_info := LocationInfo file_1 65 23 65 26
  def loc_35 : location_info := LocationInfo file_1 65 23 65 26
  def loc_36 : location_info := LocationInfo file_1 64 4 64 18
  def loc_37 : location_info := LocationInfo file_1 64 4 64 14
  def loc_38 : location_info := LocationInfo file_1 64 4 64 8
  def loc_39 : location_info := LocationInfo file_1 64 4 64 5
  def loc_40 : location_info := LocationInfo file_1 64 4 64 5
  def loc_41 : location_info := LocationInfo file_1 64 21 64 24
  def loc_42 : location_info := LocationInfo file_1 64 21 64 24
  def loc_43 : location_info := LocationInfo file_1 63 4 63 10
  def loc_44 : location_info := LocationInfo file_1 63 4 63 5
  def loc_45 : location_info := LocationInfo file_1 63 4 63 5
  def loc_46 : location_info := LocationInfo file_1 63 13 63 24
  def loc_47 : location_info := LocationInfo file_1 63 22 63 23
  def loc_50 : location_info := LocationInfo file_1 73 4 73 19
  def loc_51 : location_info := LocationInfo file_1 75 4 80 5
  def loc_52 : location_info := LocationInfo file_1 81 4 81 15
  def loc_53 : location_info := LocationInfo file_1 81 11 81 14
  def loc_54 : location_info := LocationInfo file_1 81 11 81 14
  def loc_55 : location_info := LocationInfo file_1 75 31 80 5
  def loc_56 : location_info := LocationInfo file_1 76 8 76 33
  def loc_57 : location_info := LocationInfo file_1 77 8 77 29
  def loc_58 : location_info := LocationInfo file_1 78 8 78 33
  def loc_59 : location_info := LocationInfo file_1 79 8 79 23
  def loc_60 : location_info := LocationInfo file_1 79 15 79 22
  def loc_61 : location_info := LocationInfo file_1 79 15 79 22
  def loc_62 : location_info := LocationInfo file_1 78 8 78 26
  def loc_63 : location_info := LocationInfo file_1 78 8 78 22
  def loc_64 : location_info := LocationInfo file_1 78 8 78 12
  def loc_65 : location_info := LocationInfo file_1 78 8 78 9
  def loc_66 : location_info := LocationInfo file_1 78 8 78 9
  def loc_67 : location_info := LocationInfo file_1 78 29 78 32
  def loc_68 : location_info := LocationInfo file_1 78 29 78 32
  def loc_69 : location_info := LocationInfo file_1 77 8 77 14
  def loc_70 : location_info := LocationInfo file_1 77 8 77 9
  def loc_71 : location_info := LocationInfo file_1 77 8 77 9
  def loc_72 : location_info := LocationInfo file_1 77 17 77 28
  def loc_73 : location_info := LocationInfo file_1 77 26 77 27
  def loc_74 : location_info := LocationInfo file_1 76 8 76 15
  def loc_75 : location_info := LocationInfo file_1 76 18 76 32
  def loc_76 : location_info := LocationInfo file_1 76 18 76 32
  def loc_77 : location_info := LocationInfo file_1 76 18 76 28
  def loc_78 : location_info := LocationInfo file_1 76 18 76 22
  def loc_79 : location_info := LocationInfo file_1 76 18 76 19
  def loc_80 : location_info := LocationInfo file_1 76 18 76 19
  def loc_81 : location_info := LocationInfo file_1 75 4 80 5
  def loc_82 : location_info := LocationInfo file_1 75 8 75 29
  def loc_83 : location_info := LocationInfo file_1 75 8 75 14
  def loc_84 : location_info := LocationInfo file_1 75 8 75 14
  def loc_85 : location_info := LocationInfo file_1 75 8 75 9
  def loc_86 : location_info := LocationInfo file_1 75 8 75 9
  def loc_87 : location_info := LocationInfo file_1 75 18 75 29
  def loc_88 : location_info := LocationInfo file_1 75 27 75 28

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [empty]. -/
  def struct_empty : struct_layout := {
    sl_members := [
      (some "dummy", it_layout size_t)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [entry]. -/
  def struct_entry : struct_layout := {
    sl_members := [
      (some "key", it_layout size_t),
      (some "value", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [tombstone]. -/
  def struct_tombstone : struct_layout := {
    sl_members := [
      (some "key", it_layout size_t)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of union [item_union]. -/
  def union_item_union : union_layout := {
    ul_members := [
      ("empty", layout_of struct_empty),
      ("entry", layout_of struct_entry),
      ("tombstone", layout_of struct_tombstone)
    ],
    ul_nodup := by decide, ul_size := by decide
  }

  /- Definition of struct [item]. -/
  def struct_item : struct_layout := {
    sl_members := [
      (some "tag", it_layout size_t),
      (some "u", ul_layout union_item_union)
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

  /- Definition of function [test_item_set_empty]. -/
  def impl_test_item_set_empty : function := {
    f_args := [
      ("i", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        LocInfoE loc_19 ((LocInfoE loc_20 (!{PtrOp} (LocInfoE loc_21 ("i")))) at{struct_item} "tag") <-{ IntOp size_t }
          LocInfoE loc_22 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_23 (i2v 0 i32))) ;
        locinfo: loc_12 ;
        LocInfoE loc_13 ((LocInfoE loc_14 ((LocInfoE loc_15 ((LocInfoE loc_16 (!{PtrOp} (LocInfoE loc_17 ("i")))) at{struct_item} "u")) at_union{union_item_union} "empty")) at{struct_empty} "dummy") <-{ IntOp size_t }
          LocInfoE loc_18 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_18 (i2v 0 i32))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [test_item_set_entry]. -/
  def impl_test_item_set_entry : function := {
    f_args := [
      ("i", void*),
      ("key", it_layout size_t),
      ("val", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_26 ;
        LocInfoE loc_43 ((LocInfoE loc_44 (!{PtrOp} (LocInfoE loc_45 ("i")))) at{struct_item} "tag") <-{ IntOp size_t }
          LocInfoE loc_46 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_47 (i2v 1 i32))) ;
        locinfo: loc_27 ;
        LocInfoE loc_36 ((LocInfoE loc_37 ((LocInfoE loc_38 ((LocInfoE loc_39 (!{PtrOp} (LocInfoE loc_40 ("i")))) at{struct_item} "u")) at_union{union_item_union} "entry")) at{struct_entry} "key") <-{ IntOp size_t }
          LocInfoE loc_41 (use{IntOp size_t} (LocInfoE loc_42 ("key"))) ;
        locinfo: loc_28 ;
        LocInfoE loc_29 ((LocInfoE loc_30 ((LocInfoE loc_31 ((LocInfoE loc_32 (!{PtrOp} (LocInfoE loc_33 ("i")))) at{struct_item} "u")) at_union{union_item_union} "entry")) at{struct_entry} "value") <-{ PtrOp }
          LocInfoE loc_34 (use{PtrOp} (LocInfoE loc_35 ("val"))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [test_item_modify_entry]. -/
  def impl_test_item_modify_entry : function := {
    f_args := [
      ("i", void*),
      ("key", it_layout size_t)
    ],
    f_local_vars := [
      ("old_key", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_82 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_82 ((LocInfoE loc_83 (use{IntOp size_t} (LocInfoE loc_84 ((LocInfoE loc_85 (!{PtrOp} (LocInfoE loc_86 ("i")))) at{struct_item} "tag")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_87 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_88 (i2v 1 i32)))))
        then
        locinfo: loc_56 ;
          Goto "#2"
        else
        locinfo: loc_52 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_52 ;
        Return (LocInfoE loc_53 (use{IntOp size_t} (LocInfoE loc_54 ("key"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_56 ;
        LocInfoE loc_74 ("old_key") <-{ IntOp size_t }
          LocInfoE loc_75 (use{IntOp size_t} (LocInfoE loc_76 ((LocInfoE loc_77 ((LocInfoE loc_78 ((LocInfoE loc_79 (!{PtrOp} (LocInfoE loc_80 ("i")))) at{struct_item} "u")) at_union{union_item_union} "entry")) at{struct_entry} "key"))) ;
        locinfo: loc_57 ;
        LocInfoE loc_69 ((LocInfoE loc_70 (!{PtrOp} (LocInfoE loc_71 ("i")))) at{struct_item} "tag") <-{ IntOp size_t }
          LocInfoE loc_72 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_73 (i2v 2 i32))) ;
        locinfo: loc_58 ;
        LocInfoE loc_62 ((LocInfoE loc_63 ((LocInfoE loc_64 ((LocInfoE loc_65 (!{PtrOp} (LocInfoE loc_66 ("i")))) at{struct_item} "u")) at_union{union_item_union} "tombstone")) at{struct_tombstone} "key") <-{ IntOp size_t }
          LocInfoE loc_67 (use{IntOp size_t} (LocInfoE loc_68 ("key"))) ;
        locinfo: loc_59 ;
        Return (LocInfoE loc_60 (use{IntOp size_t} (LocInfoE loc_61 ("old_key"))))
      ]> (
      <[ "#3" :=
        locinfo: loc_52 ;
        Goto "#1"
      ]> ∅)))
    )
  }
end code
end RefinedCExamples.examples.simple_union.generated_code
