import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_code
/- Generated from [tutorial/VerifyThis/t01_refinements.c]. -/
section code
  def file_0 : String := "tutorial/VerifyThis/t01_refinements.c"
  def file_1 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_1 66 2 66 47
  def loc_3 : location_info := LocationInfo file_1 66 9 66 46
  def loc_4 : location_info := LocationInfo file_1 66 9 66 32
  def loc_5 : location_info := LocationInfo file_1 66 33 66 37
  def loc_6 : location_info := LocationInfo file_1 66 33 66 37
  def loc_7 : location_info := LocationInfo file_1 66 39 66 45
  def loc_8 : location_info := LocationInfo file_1 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 15 2 15 21
  def loc_12 : location_info := LocationInfo file_0 15 9 15 20
  def loc_13 : location_info := LocationInfo file_0 15 9 15 16
  def loc_14 : location_info := LocationInfo file_0 15 10 15 11
  def loc_15 : location_info := LocationInfo file_0 15 10 15 11
  def loc_16 : location_info := LocationInfo file_0 15 14 15 15
  def loc_17 : location_info := LocationInfo file_0 15 14 15 15
  def loc_18 : location_info := LocationInfo file_0 15 19 15 20
  def loc_21 : location_info := LocationInfo file_0 28 2 28 21
  def loc_22 : location_info := LocationInfo file_0 28 9 28 20
  def loc_23 : location_info := LocationInfo file_0 28 9 28 16
  def loc_24 : location_info := LocationInfo file_0 28 10 28 11
  def loc_25 : location_info := LocationInfo file_0 28 10 28 11
  def loc_26 : location_info := LocationInfo file_0 28 14 28 15
  def loc_27 : location_info := LocationInfo file_0 28 14 28 15
  def loc_28 : location_info := LocationInfo file_0 28 19 28 20
  def loc_31 : location_info := LocationInfo file_0 59 2 59 37
  def loc_32 : location_info := LocationInfo file_0 60 2 60 38
  def loc_33 : location_info := LocationInfo file_0 61 2 61 32
  def loc_34 : location_info := LocationInfo file_0 61 9 61 31
  def loc_35 : location_info := LocationInfo file_0 61 9 61 12
  def loc_36 : location_info := LocationInfo file_0 61 9 61 12
  def loc_37 : location_info := LocationInfo file_0 61 15 61 31
  def loc_38 : location_info := LocationInfo file_0 61 15 61 27
  def loc_39 : location_info := LocationInfo file_0 61 16 61 20
  def loc_40 : location_info := LocationInfo file_0 61 16 61 20
  def loc_41 : location_info := LocationInfo file_0 61 23 61 26
  def loc_42 : location_info := LocationInfo file_0 61 23 61 26
  def loc_43 : location_info := LocationInfo file_0 61 30 61 31
  def loc_44 : location_info := LocationInfo file_0 60 22 60 37
  def loc_45 : location_info := LocationInfo file_0 60 22 60 29
  def loc_46 : location_info := LocationInfo file_0 60 23 60 24
  def loc_47 : location_info := LocationInfo file_0 60 23 60 24
  def loc_48 : location_info := LocationInfo file_0 60 27 60 28
  def loc_49 : location_info := LocationInfo file_0 60 27 60 28
  def loc_50 : location_info := LocationInfo file_0 60 32 60 33
  def loc_51 : location_info := LocationInfo file_0 60 32 60 33
  def loc_52 : location_info := LocationInfo file_0 60 36 60 37
  def loc_53 : location_info := LocationInfo file_0 60 36 60 37
  def loc_56 : location_info := LocationInfo file_0 59 21 59 36
  def loc_57 : location_info := LocationInfo file_0 59 21 59 28
  def loc_58 : location_info := LocationInfo file_0 59 22 59 23
  def loc_59 : location_info := LocationInfo file_0 59 22 59 23
  def loc_60 : location_info := LocationInfo file_0 59 26 59 27
  def loc_61 : location_info := LocationInfo file_0 59 26 59 27
  def loc_62 : location_info := LocationInfo file_0 59 31 59 32
  def loc_63 : location_info := LocationInfo file_0 59 31 59 32
  def loc_64 : location_info := LocationInfo file_0 59 35 59 36
  def loc_65 : location_info := LocationInfo file_0 59 35 59 36
  def loc_70 : location_info := LocationInfo file_0 93 2 93 37
  def loc_71 : location_info := LocationInfo file_0 94 2 94 38
  def loc_72 : location_info := LocationInfo file_0 95 2 95 32
  def loc_73 : location_info := LocationInfo file_0 95 9 95 31
  def loc_74 : location_info := LocationInfo file_0 95 9 95 12
  def loc_75 : location_info := LocationInfo file_0 95 9 95 12
  def loc_76 : location_info := LocationInfo file_0 95 15 95 31
  def loc_77 : location_info := LocationInfo file_0 95 15 95 27
  def loc_78 : location_info := LocationInfo file_0 95 16 95 20
  def loc_79 : location_info := LocationInfo file_0 95 16 95 20
  def loc_80 : location_info := LocationInfo file_0 95 23 95 26
  def loc_81 : location_info := LocationInfo file_0 95 23 95 26
  def loc_82 : location_info := LocationInfo file_0 95 30 95 31
  def loc_83 : location_info := LocationInfo file_0 94 22 94 37
  def loc_84 : location_info := LocationInfo file_0 94 22 94 29
  def loc_85 : location_info := LocationInfo file_0 94 23 94 24
  def loc_86 : location_info := LocationInfo file_0 94 23 94 24
  def loc_87 : location_info := LocationInfo file_0 94 27 94 28
  def loc_88 : location_info := LocationInfo file_0 94 27 94 28
  def loc_89 : location_info := LocationInfo file_0 94 32 94 33
  def loc_90 : location_info := LocationInfo file_0 94 32 94 33
  def loc_91 : location_info := LocationInfo file_0 94 36 94 37
  def loc_92 : location_info := LocationInfo file_0 94 36 94 37
  def loc_95 : location_info := LocationInfo file_0 93 21 93 36
  def loc_96 : location_info := LocationInfo file_0 93 21 93 28
  def loc_97 : location_info := LocationInfo file_0 93 22 93 23
  def loc_98 : location_info := LocationInfo file_0 93 22 93 23
  def loc_99 : location_info := LocationInfo file_0 93 26 93 27
  def loc_100 : location_info := LocationInfo file_0 93 26 93 27
  def loc_101 : location_info := LocationInfo file_0 93 31 93 32
  def loc_102 : location_info := LocationInfo file_0 93 31 93 32
  def loc_103 : location_info := LocationInfo file_0 93 35 93 36
  def loc_104 : location_info := LocationInfo file_0 93 35 93 36
  def loc_109 : location_info := LocationInfo file_0 104 2 104 37
  def loc_110 : location_info := LocationInfo file_0 105 2 105 38
  def loc_111 : location_info := LocationInfo file_0 106 2 106 32
  def loc_112 : location_info := LocationInfo file_0 106 9 106 31
  def loc_113 : location_info := LocationInfo file_0 106 9 106 12
  def loc_114 : location_info := LocationInfo file_0 106 9 106 12
  def loc_115 : location_info := LocationInfo file_0 106 15 106 31
  def loc_116 : location_info := LocationInfo file_0 106 15 106 27
  def loc_117 : location_info := LocationInfo file_0 106 16 106 20
  def loc_118 : location_info := LocationInfo file_0 106 16 106 20
  def loc_119 : location_info := LocationInfo file_0 106 23 106 26
  def loc_120 : location_info := LocationInfo file_0 106 23 106 26
  def loc_121 : location_info := LocationInfo file_0 106 30 106 31
  def loc_122 : location_info := LocationInfo file_0 105 22 105 37
  def loc_123 : location_info := LocationInfo file_0 105 22 105 29
  def loc_124 : location_info := LocationInfo file_0 105 23 105 24
  def loc_125 : location_info := LocationInfo file_0 105 23 105 24
  def loc_126 : location_info := LocationInfo file_0 105 27 105 28
  def loc_127 : location_info := LocationInfo file_0 105 27 105 28
  def loc_128 : location_info := LocationInfo file_0 105 32 105 33
  def loc_129 : location_info := LocationInfo file_0 105 32 105 33
  def loc_130 : location_info := LocationInfo file_0 105 36 105 37
  def loc_131 : location_info := LocationInfo file_0 105 36 105 37
  def loc_134 : location_info := LocationInfo file_0 104 21 104 36
  def loc_135 : location_info := LocationInfo file_0 104 21 104 28
  def loc_136 : location_info := LocationInfo file_0 104 22 104 23
  def loc_137 : location_info := LocationInfo file_0 104 22 104 23
  def loc_138 : location_info := LocationInfo file_0 104 26 104 27
  def loc_139 : location_info := LocationInfo file_0 104 26 104 27
  def loc_140 : location_info := LocationInfo file_0 104 31 104 32
  def loc_141 : location_info := LocationInfo file_0 104 31 104 32
  def loc_142 : location_info := LocationInfo file_0 104 35 104 36
  def loc_143 : location_info := LocationInfo file_0 104 35 104 36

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

  /- Definition of function [avg_1]. -/
  def impl_avg_1 : function := {
    f_args := [
      ("a", it_layout u32),
      ("b", it_layout u32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (LocInfoE loc_12 ((LocInfoE loc_13 ((LocInfoE loc_14 (use{IntOp u32} (LocInfoE loc_15 ("a")))) +{IntOp u32, IntOp u32} (LocInfoE loc_16 (use{IntOp u32} (LocInfoE loc_17 ("b")))))) /{IntOp u32, IntOp u32} (LocInfoE loc_18 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_18 (i2v 2 i32))))))
      ]> ∅
    )
  }

  /- Definition of function [avg_2]. -/
  def impl_avg_2 : function := {
    f_args := [
      ("a", it_layout u32),
      ("b", it_layout u32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_21 ;
        Return (LocInfoE loc_22 ((LocInfoE loc_23 ((LocInfoE loc_24 (use{IntOp u32} (LocInfoE loc_25 ("a")))) +{IntOp u32, IntOp u32} (LocInfoE loc_26 (use{IntOp u32} (LocInfoE loc_27 ("b")))))) /{IntOp u32, IntOp u32} (LocInfoE loc_28 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_28 (i2v 2 i32))))))
      ]> ∅
    )
  }

  /- Definition of function [avg_3]. -/
  def impl_avg_3 : function := {
    f_args := [
      ("a", it_layout u32),
      ("b", it_layout u32)
    ],
    f_local_vars := [
      ("low", it_layout u32),
      ("high", it_layout u32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "low" <-{ IntOp u32 } LocInfoE loc_56 (IfE (IntOp i32)
          (LocInfoE loc_57 ((LocInfoE loc_58 (use{IntOp u32} (LocInfoE loc_59 ("a")))) <{IntOp u32, IntOp u32, i32} (LocInfoE loc_60 (use{IntOp u32} (LocInfoE loc_61 ("b"))))))
          (LocInfoE loc_62 (use{IntOp u32} (LocInfoE loc_63 ("a"))))
          (LocInfoE loc_64 (use{IntOp u32} (LocInfoE loc_65 ("b"))))) ;
        "high" <-{ IntOp u32 } LocInfoE loc_44 (IfE (IntOp i32)
          (LocInfoE loc_45 ((LocInfoE loc_46 (use{IntOp u32} (LocInfoE loc_47 ("a")))) <{IntOp u32, IntOp u32, i32} (LocInfoE loc_48 (use{IntOp u32} (LocInfoE loc_49 ("b"))))))
          (LocInfoE loc_50 (use{IntOp u32} (LocInfoE loc_51 ("b"))))
          (LocInfoE loc_52 (use{IntOp u32} (LocInfoE loc_53 ("a"))))) ;
        locinfo: loc_33 ;
        Return (LocInfoE loc_34 ((LocInfoE loc_35 (use{IntOp u32} (LocInfoE loc_36 ("low")))) +{IntOp u32, IntOp u32} (LocInfoE loc_37 ((LocInfoE loc_38 ((LocInfoE loc_39 (use{IntOp u32} (LocInfoE loc_40 ("high")))) -{IntOp u32, IntOp u32} (LocInfoE loc_41 (use{IntOp u32} (LocInfoE loc_42 ("low")))))) /{IntOp u32, IntOp u32} (LocInfoE loc_43 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_43 (i2v 2 i32))))))))
      ]> ∅
    )
  }

  /- Definition of function [avg_4]. -/
  def impl_avg_4 : function := {
    f_args := [
      ("a", it_layout u32),
      ("b", it_layout u32)
    ],
    f_local_vars := [
      ("low", it_layout u32),
      ("high", it_layout u32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "low" <-{ IntOp u32 } LocInfoE loc_95 (IfE (IntOp i32)
          (LocInfoE loc_96 ((LocInfoE loc_97 (use{IntOp u32} (LocInfoE loc_98 ("a")))) <{IntOp u32, IntOp u32, i32} (LocInfoE loc_99 (use{IntOp u32} (LocInfoE loc_100 ("b"))))))
          (LocInfoE loc_101 (use{IntOp u32} (LocInfoE loc_102 ("a"))))
          (LocInfoE loc_103 (use{IntOp u32} (LocInfoE loc_104 ("b"))))) ;
        "high" <-{ IntOp u32 } LocInfoE loc_83 (IfE (IntOp i32)
          (LocInfoE loc_84 ((LocInfoE loc_85 (use{IntOp u32} (LocInfoE loc_86 ("a")))) <{IntOp u32, IntOp u32, i32} (LocInfoE loc_87 (use{IntOp u32} (LocInfoE loc_88 ("b"))))))
          (LocInfoE loc_89 (use{IntOp u32} (LocInfoE loc_90 ("b"))))
          (LocInfoE loc_91 (use{IntOp u32} (LocInfoE loc_92 ("a"))))) ;
        locinfo: loc_72 ;
        Return (LocInfoE loc_73 ((LocInfoE loc_74 (use{IntOp u32} (LocInfoE loc_75 ("low")))) +{IntOp u32, IntOp u32} (LocInfoE loc_76 ((LocInfoE loc_77 ((LocInfoE loc_78 (use{IntOp u32} (LocInfoE loc_79 ("high")))) -{IntOp u32, IntOp u32} (LocInfoE loc_80 (use{IntOp u32} (LocInfoE loc_81 ("low")))))) /{IntOp u32, IntOp u32} (LocInfoE loc_82 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_82 (i2v 2 i32))))))))
      ]> ∅
    )
  }

  /- Definition of function [avg_5]. -/
  def impl_avg_5 : function := {
    f_args := [
      ("a", it_layout u32),
      ("b", it_layout u32)
    ],
    f_local_vars := [
      ("low", it_layout u32),
      ("high", it_layout u32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "low" <-{ IntOp u32 } LocInfoE loc_134 (IfE (IntOp i32)
          (LocInfoE loc_135 ((LocInfoE loc_136 (use{IntOp u32} (LocInfoE loc_137 ("a")))) <{IntOp u32, IntOp u32, i32} (LocInfoE loc_138 (use{IntOp u32} (LocInfoE loc_139 ("b"))))))
          (LocInfoE loc_140 (use{IntOp u32} (LocInfoE loc_141 ("a"))))
          (LocInfoE loc_142 (use{IntOp u32} (LocInfoE loc_143 ("b"))))) ;
        "high" <-{ IntOp u32 } LocInfoE loc_122 (IfE (IntOp i32)
          (LocInfoE loc_123 ((LocInfoE loc_124 (use{IntOp u32} (LocInfoE loc_125 ("a")))) <{IntOp u32, IntOp u32, i32} (LocInfoE loc_126 (use{IntOp u32} (LocInfoE loc_127 ("b"))))))
          (LocInfoE loc_128 (use{IntOp u32} (LocInfoE loc_129 ("b"))))
          (LocInfoE loc_130 (use{IntOp u32} (LocInfoE loc_131 ("a"))))) ;
        locinfo: loc_111 ;
        Return (LocInfoE loc_112 ((LocInfoE loc_113 (use{IntOp u32} (LocInfoE loc_114 ("low")))) +{IntOp u32, IntOp u32} (LocInfoE loc_115 ((LocInfoE loc_116 ((LocInfoE loc_117 (use{IntOp u32} (LocInfoE loc_118 ("high")))) -{IntOp u32, IntOp u32} (LocInfoE loc_119 (use{IntOp u32} (LocInfoE loc_120 ("low")))))) /{IntOp u32, IntOp u32} (LocInfoE loc_121 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_121 (i2v 2 i32))))))))
      ]> ∅
    )
  }
end code
end RefinedCExamples.tutorial.VerifyThis.t01_refinements.generated_code
