import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t07_arrays.generated_code
/- Generated from [tutorial/t07_arrays.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "tutorial/t07_arrays.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 23 2 23 16
  def loc_12 : location_info := LocationInfo file_1 24 2 24 16
  def loc_13 : location_info := LocationInfo file_1 25 2 25 12
  def loc_14 : location_info := LocationInfo file_1 25 2 25 7
  def loc_15 : location_info := LocationInfo file_1 25 2 25 7
  def loc_16 : location_info := LocationInfo file_1 25 2 25 4
  def loc_17 : location_info := LocationInfo file_1 25 2 25 4
  def loc_18 : location_info := LocationInfo file_1 25 5 25 6
  def loc_19 : location_info := LocationInfo file_1 25 5 25 6
  def loc_20 : location_info := LocationInfo file_1 25 10 25 11
  def loc_21 : location_info := LocationInfo file_1 25 10 25 11
  def loc_22 : location_info := LocationInfo file_1 24 2 24 7
  def loc_23 : location_info := LocationInfo file_1 24 2 24 7
  def loc_24 : location_info := LocationInfo file_1 24 2 24 4
  def loc_25 : location_info := LocationInfo file_1 24 2 24 4
  def loc_26 : location_info := LocationInfo file_1 24 5 24 6
  def loc_27 : location_info := LocationInfo file_1 24 5 24 6
  def loc_28 : location_info := LocationInfo file_1 24 10 24 15
  def loc_29 : location_info := LocationInfo file_1 24 10 24 15
  def loc_30 : location_info := LocationInfo file_1 24 10 24 15
  def loc_31 : location_info := LocationInfo file_1 24 10 24 12
  def loc_32 : location_info := LocationInfo file_1 24 10 24 12
  def loc_33 : location_info := LocationInfo file_1 24 13 24 14
  def loc_34 : location_info := LocationInfo file_1 24 13 24 14
  def loc_35 : location_info := LocationInfo file_1 23 10 23 15
  def loc_36 : location_info := LocationInfo file_1 23 10 23 15
  def loc_37 : location_info := LocationInfo file_1 23 10 23 15
  def loc_38 : location_info := LocationInfo file_1 23 10 23 12
  def loc_39 : location_info := LocationInfo file_1 23 10 23 12
  def loc_40 : location_info := LocationInfo file_1 23 13 23 14
  def loc_41 : location_info := LocationInfo file_1 23 13 23 14
  def loc_46 : location_info := LocationInfo file_1 33 2 33 20
  def loc_47 : location_info := LocationInfo file_1 34 2 34 20
  def loc_48 : location_info := LocationInfo file_1 34 2 34 9
  def loc_49 : location_info := LocationInfo file_1 34 2 34 9
  def loc_50 : location_info := LocationInfo file_1 34 10 34 12
  def loc_51 : location_info := LocationInfo file_1 34 10 34 12
  def loc_52 : location_info := LocationInfo file_1 34 14 34 15
  def loc_53 : location_info := LocationInfo file_1 34 17 34 18
  def loc_54 : location_info := LocationInfo file_1 33 2 33 9
  def loc_55 : location_info := LocationInfo file_1 33 2 33 9
  def loc_56 : location_info := LocationInfo file_1 33 10 33 12
  def loc_57 : location_info := LocationInfo file_1 33 10 33 12
  def loc_58 : location_info := LocationInfo file_1 33 14 33 15
  def loc_59 : location_info := LocationInfo file_1 33 17 33 18
  def loc_62 : location_info := LocationInfo file_1 50 2 50 23
  def loc_63 : location_info := LocationInfo file_1 52 2 52 14
  def loc_64 : location_info := LocationInfo file_1 61 2 63 3
  def loc_65 : location_info := LocationInfo file_1 61 6 61 16
  def loc_66 : location_info := LocationInfo file_1 61 2 63 3
  def loc_67 : location_info := LocationInfo file_1 65 2 65 13
  def loc_68 : location_info := LocationInfo file_1 65 9 65 12
  def loc_69 : location_info := LocationInfo file_1 65 9 65 12
  def loc_70 : location_info := LocationInfo file_1 61 28 63 3
  def loc_71 : location_info := LocationInfo file_1 62 4 62 32
  def loc_72 : location_info := LocationInfo file_1 61 2 63 3
  def loc_74 : location_info := LocationInfo file_1 61 24 61 25
  def loc_75 : location_info := LocationInfo file_1 62 24 62 32
  def loc_76 : location_info := LocationInfo file_1 62 24 62 27
  def loc_77 : location_info := LocationInfo file_1 62 30 62 31
  def loc_78 : location_info := LocationInfo file_1 62 30 62 31
  def loc_79 : location_info := LocationInfo file_1 62 4 62 32
  def loc_80 : location_info := LocationInfo file_1 62 7 62 22
  def loc_81 : location_info := LocationInfo file_1 62 7 62 12
  def loc_82 : location_info := LocationInfo file_1 62 7 62 12
  def loc_83 : location_info := LocationInfo file_1 62 7 62 12
  def loc_84 : location_info := LocationInfo file_1 62 7 62 9
  def loc_85 : location_info := LocationInfo file_1 62 7 62 9
  def loc_86 : location_info := LocationInfo file_1 62 10 62 11
  def loc_87 : location_info := LocationInfo file_1 62 10 62 11
  def loc_88 : location_info := LocationInfo file_1 62 15 62 22
  def loc_89 : location_info := LocationInfo file_1 62 15 62 22
  def loc_90 : location_info := LocationInfo file_1 62 15 62 22
  def loc_91 : location_info := LocationInfo file_1 62 15 62 17
  def loc_92 : location_info := LocationInfo file_1 62 15 62 17
  def loc_93 : location_info := LocationInfo file_1 62 18 62 21
  def loc_94 : location_info := LocationInfo file_1 62 18 62 21
  def loc_95 : location_info := LocationInfo file_1 61 17 61 22
  def loc_96 : location_info := LocationInfo file_1 61 17 61 18
  def loc_97 : location_info := LocationInfo file_1 61 17 61 18
  def loc_98 : location_info := LocationInfo file_1 61 21 61 22
  def loc_99 : location_info := LocationInfo file_1 61 21 61 22
  def loc_100 : location_info := LocationInfo file_1 61 14 61 15
  def loc_103 : location_info := LocationInfo file_1 52 12 52 13
  def loc_106 : location_info := LocationInfo file_1 50 13 50 23
  def loc_107 : location_info := LocationInfo file_1 50 20 50 22
  def loc_108 : location_info := LocationInfo file_1 50 21 50 22
  def loc_109 : location_info := LocationInfo file_1 50 2 50 23
  def loc_110 : location_info := LocationInfo file_1 50 5 50 11
  def loc_111 : location_info := LocationInfo file_1 50 5 50 6
  def loc_112 : location_info := LocationInfo file_1 50 5 50 6
  def loc_113 : location_info := LocationInfo file_1 50 10 50 11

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

  /- Definition of function [permute]. -/
  def impl_permute : function := {
    f_args := [
      ("ar", void*),
      ("i", it_layout i32),
      ("j", it_layout i32)
    ],
    f_local_vars := [
      ("k", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "k" <-{ IntOp i32 }
          LocInfoE loc_35 (use{IntOp i32} (LocInfoE loc_37 ((LocInfoE loc_38 (!{PtrOp} (LocInfoE loc_39 ("ar")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_40 (use{IntOp i32} (LocInfoE loc_41 ("i"))))))) ;
        locinfo: loc_12 ;
        LocInfoE loc_23 ((LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ("ar")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_26 (use{IntOp i32} (LocInfoE loc_27 ("i"))))) <-{ IntOp i32 }
          LocInfoE loc_28 (use{IntOp i32} (LocInfoE loc_30 ((LocInfoE loc_31 (!{PtrOp} (LocInfoE loc_32 ("ar")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_33 (use{IntOp i32} (LocInfoE loc_34 ("j"))))))) ;
        locinfo: loc_13 ;
        LocInfoE loc_15 ((LocInfoE loc_16 (!{PtrOp} (LocInfoE loc_17 ("ar")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_18 (use{IntOp i32} (LocInfoE loc_19 ("j"))))) <-{ IntOp i32 }
          LocInfoE loc_20 (use{IntOp i32} (LocInfoE loc_21 ("k"))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [use_permute]. -/
  def impl_use_permute (global_permute : loc): function := {
    f_args := [
      ("ar", void*),
      ("n", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_46 ;
        expr: (LocInfoE loc_46 (Call (LocInfoE loc_55 (global_permute)) [ LocInfoE loc_56 (use{PtrOp} (LocInfoE loc_57 ("ar"))) ,
        LocInfoE loc_58 (i2v 1 i32) ,
        LocInfoE loc_59 (i2v 2 i32) ])) ;
        locinfo: loc_47 ;
        expr: (LocInfoE loc_47 (Call (LocInfoE loc_49 (global_permute)) [ LocInfoE loc_50 (use{PtrOp} (LocInfoE loc_51 ("ar"))) ,
        LocInfoE loc_52 (i2v 1 i32) ,
        LocInfoE loc_53 (i2v 2 i32) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [min_array]. -/
  def impl_min_array : function := {
    f_args := [
      ("ar", void*),
      ("n", it_layout i32)
    ],
    f_local_vars := [
      ("i", it_layout i32),
      ("res", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_110 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_110 ((LocInfoE loc_111 (use{IntOp i32} (LocInfoE loc_112 ("n")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_113 (i2v 0 i32)))
        then
        locinfo: loc_106 ;
          Goto "#8"
        else
        Goto "#9"
      ]> (
      <[ "#1" :=
        "res" <-{ IntOp i32 } LocInfoE loc_103 (i2v 0 i32) ;
        "i" <-{ IntOp i32 } LocInfoE loc_100 (i2v 1 i32) ;
        locinfo: loc_66 ;
        Goto "#2"
      ]> (
      <[ "#2" :=
        locinfo: loc_95 ;
        if{IntOp i32, none}: LocInfoE loc_95 ((LocInfoE loc_96 (use{IntOp i32} (LocInfoE loc_97 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_98 (use{IntOp i32} (LocInfoE loc_99 ("n")))))
        then
        locinfo: loc_80 ;
          Goto "#3"
        else
        locinfo: loc_67 ;
          Goto "#4"
      ]> (
      <[ "#3" :=
        locinfo: loc_80 ;
        if{IntOp i32, some "#5"}: LocInfoE loc_80 ((LocInfoE loc_81 (use{IntOp i32} (LocInfoE loc_83 ((LocInfoE loc_84 (!{PtrOp} (LocInfoE loc_85 ("ar")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_86 (use{IntOp i32} (LocInfoE loc_87 ("i")))))))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_88 (use{IntOp i32} (LocInfoE loc_90 ((LocInfoE loc_91 (!{PtrOp} (LocInfoE loc_92 ("ar")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_93 (use{IntOp i32} (LocInfoE loc_94 ("res")))))))))
        then
        locinfo: loc_75 ;
          Goto "#6"
        else
        locinfo: loc_72 ;
          Goto "#7"
      ]> (
      <[ "#4" :=
        locinfo: loc_67 ;
        Return (LocInfoE loc_68 (use{IntOp i32} (LocInfoE loc_69 ("res"))))
      ]> (
      <[ "#5" :=
        locinfo: loc_72 ;
        Goto "__cerb_continue0"
      ]> (
      <[ "#6" :=
        locinfo: loc_75 ;
        LocInfoE loc_76 ("res") <-{ IntOp i32 }
          LocInfoE loc_77 (use{IntOp i32} (LocInfoE loc_78 ("i"))) ;
        locinfo: loc_72 ;
        Goto "#5"
      ]> (
      <[ "#7" :=
        locinfo: loc_72 ;
        Goto "#5"
      ]> (
      <[ "#8" :=
        locinfo: loc_106 ;
        Return (LocInfoE loc_107 (UnOp NegOp (IntOp i32) (LocInfoE loc_108 (i2v 1 i32))))
      ]> (
      <[ "#9" :=
        Goto "#1"
      ]> (
      <[ "__cerb_continue0" :=
        LocInfoE loc_74 ("i") <-{ IntOp i32 }
          (use{IntOp i32} (LocInfoE loc_74 ("i"))) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        locinfo: loc_66 ;
        Goto "#2"
      ]> ∅))))))))))
    )
  }
end code
end RefinedCExamples.tutorial.t07_arrays.generated_code
