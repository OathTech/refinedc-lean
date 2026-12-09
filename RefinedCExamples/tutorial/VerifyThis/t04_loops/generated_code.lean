import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.VerifyThis.t04_loops.generated_code
/- Generated from [tutorial/VerifyThis/t04_loops.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "tutorial/VerifyThis/t04_loops.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 20 2 20 23
  def loc_12 : location_info := LocationInfo file_1 21 2 21 28
  def loc_13 : location_info := LocationInfo file_1 22 2 27 3
  def loc_14 : location_info := LocationInfo file_1 28 2 28 18
  def loc_15 : location_info := LocationInfo file_1 28 9 28 17
  def loc_16 : location_info := LocationInfo file_1 28 9 28 17
  def loc_17 : location_info := LocationInfo file_1 22 30 27 3
  def loc_18 : location_info := LocationInfo file_1 23 4 23 18
  def loc_19 : location_info := LocationInfo file_1 24 4 24 23
  def loc_20 : location_info := LocationInfo file_1 25 4 25 17
  def loc_21 : location_info := LocationInfo file_1 26 4 26 12
  def loc_22 : location_info := LocationInfo file_1 26 4 26 5
  def loc_23 : location_info := LocationInfo file_1 26 8 26 11
  def loc_24 : location_info := LocationInfo file_1 26 8 26 11
  def loc_25 : location_info := LocationInfo file_1 25 4 25 12
  def loc_26 : location_info := LocationInfo file_1 25 15 25 16
  def loc_27 : location_info := LocationInfo file_1 25 15 25 16
  def loc_28 : location_info := LocationInfo file_1 24 4 24 11
  def loc_29 : location_info := LocationInfo file_1 24 4 24 5
  def loc_30 : location_info := LocationInfo file_1 24 4 24 5
  def loc_31 : location_info := LocationInfo file_1 24 14 24 22
  def loc_32 : location_info := LocationInfo file_1 24 14 24 22
  def loc_33 : location_info := LocationInfo file_1 23 4 23 7
  def loc_34 : location_info := LocationInfo file_1 23 10 23 17
  def loc_35 : location_info := LocationInfo file_1 23 10 23 17
  def loc_36 : location_info := LocationInfo file_1 23 10 23 11
  def loc_37 : location_info := LocationInfo file_1 23 10 23 11
  def loc_38 : location_info := LocationInfo file_1 22 9 22 28
  def loc_39 : location_info := LocationInfo file_1 22 9 22 10
  def loc_40 : location_info := LocationInfo file_1 22 9 22 10
  def loc_41 : location_info := LocationInfo file_1 22 14 22 28
  def loc_42 : location_info := LocationInfo file_1 21 2 21 10
  def loc_43 : location_info := LocationInfo file_1 21 13 21 27
  def loc_46 : location_info := LocationInfo file_1 35 2 35 23
  def loc_47 : location_info := LocationInfo file_1 36 2 36 28
  def loc_48 : location_info := LocationInfo file_1 40 2 45 3
  def loc_49 : location_info := LocationInfo file_1 46 2 46 18
  def loc_50 : location_info := LocationInfo file_1 46 9 46 17
  def loc_51 : location_info := LocationInfo file_1 46 9 46 17
  def loc_52 : location_info := LocationInfo file_1 40 30 45 3
  def loc_53 : location_info := LocationInfo file_1 41 4 41 18
  def loc_54 : location_info := LocationInfo file_1 42 4 42 23
  def loc_55 : location_info := LocationInfo file_1 43 4 43 17
  def loc_56 : location_info := LocationInfo file_1 44 4 44 12
  def loc_57 : location_info := LocationInfo file_1 44 4 44 5
  def loc_58 : location_info := LocationInfo file_1 44 8 44 11
  def loc_59 : location_info := LocationInfo file_1 44 8 44 11
  def loc_60 : location_info := LocationInfo file_1 43 4 43 12
  def loc_61 : location_info := LocationInfo file_1 43 15 43 16
  def loc_62 : location_info := LocationInfo file_1 43 15 43 16
  def loc_63 : location_info := LocationInfo file_1 42 4 42 11
  def loc_64 : location_info := LocationInfo file_1 42 4 42 5
  def loc_65 : location_info := LocationInfo file_1 42 4 42 5
  def loc_66 : location_info := LocationInfo file_1 42 14 42 22
  def loc_67 : location_info := LocationInfo file_1 42 14 42 22
  def loc_68 : location_info := LocationInfo file_1 41 4 41 7
  def loc_69 : location_info := LocationInfo file_1 41 10 41 17
  def loc_70 : location_info := LocationInfo file_1 41 10 41 17
  def loc_71 : location_info := LocationInfo file_1 41 10 41 11
  def loc_72 : location_info := LocationInfo file_1 41 10 41 11
  def loc_73 : location_info := LocationInfo file_1 40 9 40 28
  def loc_74 : location_info := LocationInfo file_1 40 9 40 10
  def loc_75 : location_info := LocationInfo file_1 40 9 40 10
  def loc_76 : location_info := LocationInfo file_1 40 14 40 28
  def loc_77 : location_info := LocationInfo file_1 36 2 36 10
  def loc_78 : location_info := LocationInfo file_1 36 13 36 27
  def loc_81 : location_info := LocationInfo file_1 54 2 58 3
  def loc_82 : location_info := LocationInfo file_1 54 27 56 3
  def loc_83 : location_info := LocationInfo file_1 55 4 55 11
  def loc_84 : location_info := LocationInfo file_1 55 4 55 6
  def loc_85 : location_info := LocationInfo file_1 55 5 55 6
  def loc_86 : location_info := LocationInfo file_1 55 5 55 6
  def loc_87 : location_info := LocationInfo file_1 55 9 55 10
  def loc_88 : location_info := LocationInfo file_1 55 9 55 10
  def loc_89 : location_info := LocationInfo file_1 56 9 58 3
  def loc_90 : location_info := LocationInfo file_1 57 4 57 27
  def loc_91 : location_info := LocationInfo file_1 57 4 57 10
  def loc_92 : location_info := LocationInfo file_1 57 4 57 10
  def loc_93 : location_info := LocationInfo file_1 57 11 57 22
  def loc_94 : location_info := LocationInfo file_1 57 12 57 22
  def loc_95 : location_info := LocationInfo file_1 57 12 57 16
  def loc_96 : location_info := LocationInfo file_1 57 12 57 16
  def loc_97 : location_info := LocationInfo file_1 57 14 57 15
  def loc_98 : location_info := LocationInfo file_1 57 14 57 15
  def loc_99 : location_info := LocationInfo file_1 57 24 57 25
  def loc_100 : location_info := LocationInfo file_1 57 24 57 25
  def loc_101 : location_info := LocationInfo file_1 54 5 54 25
  def loc_102 : location_info := LocationInfo file_1 54 5 54 7
  def loc_103 : location_info := LocationInfo file_1 54 5 54 7
  def loc_104 : location_info := LocationInfo file_1 54 6 54 7
  def loc_105 : location_info := LocationInfo file_1 54 6 54 7
  def loc_106 : location_info := LocationInfo file_1 54 11 54 25
  def loc_109 : location_info := LocationInfo file_1 62 2 62 18
  def loc_110 : location_info := LocationInfo file_1 63 2 65 3
  def loc_111 : location_info := LocationInfo file_1 66 2 66 11
  def loc_112 : location_info := LocationInfo file_1 66 2 66 6
  def loc_113 : location_info := LocationInfo file_1 66 3 66 6
  def loc_114 : location_info := LocationInfo file_1 66 3 66 6
  def loc_115 : location_info := LocationInfo file_1 66 9 66 10
  def loc_116 : location_info := LocationInfo file_1 66 9 66 10
  def loc_117 : location_info := LocationInfo file_1 63 32 65 3
  def loc_118 : location_info := LocationInfo file_1 64 4 64 24
  def loc_119 : location_info := LocationInfo file_1 64 4 64 7
  def loc_120 : location_info := LocationInfo file_1 64 10 64 23
  def loc_121 : location_info := LocationInfo file_1 64 11 64 23
  def loc_122 : location_info := LocationInfo file_1 64 11 64 17
  def loc_123 : location_info := LocationInfo file_1 64 11 64 17
  def loc_124 : location_info := LocationInfo file_1 64 13 64 16
  def loc_125 : location_info := LocationInfo file_1 64 13 64 16
  def loc_126 : location_info := LocationInfo file_1 63 8 63 30
  def loc_127 : location_info := LocationInfo file_1 63 8 63 12
  def loc_128 : location_info := LocationInfo file_1 63 8 63 12
  def loc_129 : location_info := LocationInfo file_1 63 9 63 12
  def loc_130 : location_info := LocationInfo file_1 63 9 63 12
  def loc_131 : location_info := LocationInfo file_1 63 16 63 30
  def loc_132 : location_info := LocationInfo file_1 62 16 62 17
  def loc_133 : location_info := LocationInfo file_1 62 16 62 17
  def loc_138 : location_info := LocationInfo file_1 73 2 73 18
  def loc_139 : location_info := LocationInfo file_1 77 2 79 3
  def loc_140 : location_info := LocationInfo file_1 80 2 80 11
  def loc_141 : location_info := LocationInfo file_1 80 2 80 6
  def loc_142 : location_info := LocationInfo file_1 80 3 80 6
  def loc_143 : location_info := LocationInfo file_1 80 3 80 6
  def loc_144 : location_info := LocationInfo file_1 80 9 80 10
  def loc_145 : location_info := LocationInfo file_1 80 9 80 10
  def loc_146 : location_info := LocationInfo file_1 77 32 79 3
  def loc_147 : location_info := LocationInfo file_1 78 4 78 24
  def loc_148 : location_info := LocationInfo file_1 78 4 78 7
  def loc_149 : location_info := LocationInfo file_1 78 10 78 23
  def loc_150 : location_info := LocationInfo file_1 78 11 78 23
  def loc_151 : location_info := LocationInfo file_1 78 11 78 17
  def loc_152 : location_info := LocationInfo file_1 78 11 78 17
  def loc_153 : location_info := LocationInfo file_1 78 13 78 16
  def loc_154 : location_info := LocationInfo file_1 78 13 78 16
  def loc_155 : location_info := LocationInfo file_1 77 8 77 30
  def loc_156 : location_info := LocationInfo file_1 77 8 77 12
  def loc_157 : location_info := LocationInfo file_1 77 8 77 12
  def loc_158 : location_info := LocationInfo file_1 77 9 77 12
  def loc_159 : location_info := LocationInfo file_1 77 9 77 12
  def loc_160 : location_info := LocationInfo file_1 77 16 77 30
  def loc_161 : location_info := LocationInfo file_1 73 16 73 17
  def loc_162 : location_info := LocationInfo file_1 73 16 73 17

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [list_node]. -/
  def struct_list_node : struct_layout := {
    sl_members := [
      (some "val", it_layout i32),
      (none, Layout 4 0),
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

  /- Definition of function [reverse_1]. -/
  def impl_reverse_1 : function := {
    f_args := [
      ("l", void*)
    ],
    f_local_vars := [
      ("reversed", void*),
      ("tmp", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_12 ;
        LocInfoE loc_42 ("reversed") <-{ PtrOp } LocInfoE loc_43 (NULL) ;
        locinfo: loc_13 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_38 ;
        if{IntOp i32, none}: LocInfoE loc_38 ((LocInfoE loc_39 (use{PtrOp} (LocInfoE loc_40 ("l")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_41 (NULL)))
        then
        locinfo: loc_18 ;
          Goto "#2"
        else
        locinfo: loc_14 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_18 ;
        LocInfoE loc_33 ("tmp") <-{ PtrOp }
          LocInfoE loc_34 (use{PtrOp} (LocInfoE loc_35 ((LocInfoE loc_36 (!{PtrOp} (LocInfoE loc_37 ("l")))) at{struct_list_node} "next"))) ;
        locinfo: loc_19 ;
        LocInfoE loc_28 ((LocInfoE loc_29 (!{PtrOp} (LocInfoE loc_30 ("l")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_31 (use{PtrOp} (LocInfoE loc_32 ("reversed"))) ;
        locinfo: loc_20 ;
        LocInfoE loc_25 ("reversed") <-{ PtrOp }
          LocInfoE loc_26 (use{PtrOp} (LocInfoE loc_27 ("l"))) ;
        locinfo: loc_21 ;
        LocInfoE loc_22 ("l") <-{ PtrOp }
          LocInfoE loc_23 (use{PtrOp} (LocInfoE loc_24 ("tmp"))) ;
        locinfo: loc_13 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_14 ;
        Return (LocInfoE loc_15 (use{PtrOp} (LocInfoE loc_16 ("reversed"))))
      ]> ∅)))
    )
  }

  /- Definition of function [reverse_2]. -/
  def impl_reverse_2 : function := {
    f_args := [
      ("l", void*)
    ],
    f_local_vars := [
      ("reversed", void*),
      ("tmp", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_47 ;
        LocInfoE loc_77 ("reversed") <-{ PtrOp } LocInfoE loc_78 (NULL) ;
        locinfo: loc_48 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_73 ;
        if{IntOp i32, none}: LocInfoE loc_73 ((LocInfoE loc_74 (use{PtrOp} (LocInfoE loc_75 ("l")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_76 (NULL)))
        then
        locinfo: loc_53 ;
          Goto "#2"
        else
        locinfo: loc_49 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_53 ;
        LocInfoE loc_68 ("tmp") <-{ PtrOp }
          LocInfoE loc_69 (use{PtrOp} (LocInfoE loc_70 ((LocInfoE loc_71 (!{PtrOp} (LocInfoE loc_72 ("l")))) at{struct_list_node} "next"))) ;
        locinfo: loc_54 ;
        LocInfoE loc_63 ((LocInfoE loc_64 (!{PtrOp} (LocInfoE loc_65 ("l")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_66 (use{PtrOp} (LocInfoE loc_67 ("reversed"))) ;
        locinfo: loc_55 ;
        LocInfoE loc_60 ("reversed") <-{ PtrOp }
          LocInfoE loc_61 (use{PtrOp} (LocInfoE loc_62 ("l"))) ;
        locinfo: loc_56 ;
        LocInfoE loc_57 ("l") <-{ PtrOp }
          LocInfoE loc_58 (use{PtrOp} (LocInfoE loc_59 ("tmp"))) ;
        locinfo: loc_48 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_49 ;
        Return (LocInfoE loc_50 (use{PtrOp} (LocInfoE loc_51 ("reversed"))))
      ]> ∅)))
    )
  }

  /- Definition of function [append]. -/
  def impl_append (global_append : loc): function := {
    f_args := [
      ("l", void*),
      ("k", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_101 ;
        if{IntOp i32, none}: LocInfoE loc_101 ((LocInfoE loc_102 (use{PtrOp} (LocInfoE loc_104 (!{PtrOp} (LocInfoE loc_105 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_106 (NULL)))
        then
        locinfo: loc_83 ;
          Goto "#1"
        else
        locinfo: loc_90 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_83 ;
        LocInfoE loc_85 (!{PtrOp} (LocInfoE loc_86 ("l"))) <-{ PtrOp }
          LocInfoE loc_87 (use{PtrOp} (LocInfoE loc_88 ("k"))) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_90 ;
        expr: (LocInfoE loc_90 (Call (LocInfoE loc_92 (global_append)) [ LocInfoE loc_93 (&(LocInfoE loc_94 ((LocInfoE loc_95 (!{PtrOp} (LocInfoE loc_97 (!{PtrOp} (LocInfoE loc_98 ("l")))))) at{struct_list_node} "next"))) ,
        LocInfoE loc_99 (use{PtrOp} (LocInfoE loc_100 ("k"))) ])) ;
        Return (VOID)
      ]> ∅))
    )
  }

  /- Definition of function [append_loop_1]. -/
  def impl_append_loop_1 : function := {
    f_args := [
      ("l", void*),
      ("k", void*)
    ],
    f_local_vars := [
      ("end", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "end" <-{ PtrOp }
          LocInfoE loc_132 (use{PtrOp} (LocInfoE loc_133 ("l"))) ;
        locinfo: loc_110 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_126 ;
        if{IntOp i32, none}: LocInfoE loc_126 ((LocInfoE loc_127 (use{PtrOp} (LocInfoE loc_129 (!{PtrOp} (LocInfoE loc_130 ("end")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_131 (NULL)))
        then
        locinfo: loc_118 ;
          Goto "#2"
        else
        locinfo: loc_111 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_118 ;
        LocInfoE loc_119 ("end") <-{ PtrOp }
          LocInfoE loc_120 (&(LocInfoE loc_121 ((LocInfoE loc_122 (!{PtrOp} (LocInfoE loc_124 (!{PtrOp} (LocInfoE loc_125 ("end")))))) at{struct_list_node} "next"))) ;
        locinfo: loc_110 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_111 ;
        LocInfoE loc_113 (!{PtrOp} (LocInfoE loc_114 ("end"))) <-{ PtrOp }
          LocInfoE loc_115 (use{PtrOp} (LocInfoE loc_116 ("k"))) ;
        Return (VOID)
      ]> ∅)))
    )
  }

  /- Definition of function [append_loop_2]. -/
  def impl_append_loop_2 : function := {
    f_args := [
      ("l", void*),
      ("k", void*)
    ],
    f_local_vars := [
      ("end", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "end" <-{ PtrOp }
          LocInfoE loc_161 (use{PtrOp} (LocInfoE loc_162 ("l"))) ;
        locinfo: loc_139 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_155 ;
        if{IntOp i32, none}: LocInfoE loc_155 ((LocInfoE loc_156 (use{PtrOp} (LocInfoE loc_158 (!{PtrOp} (LocInfoE loc_159 ("end")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_160 (NULL)))
        then
        locinfo: loc_147 ;
          Goto "#2"
        else
        locinfo: loc_140 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_147 ;
        LocInfoE loc_148 ("end") <-{ PtrOp }
          LocInfoE loc_149 (&(LocInfoE loc_150 ((LocInfoE loc_151 (!{PtrOp} (LocInfoE loc_153 (!{PtrOp} (LocInfoE loc_154 ("end")))))) at{struct_list_node} "next"))) ;
        locinfo: loc_139 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_140 ;
        LocInfoE loc_142 (!{PtrOp} (LocInfoE loc_143 ("end"))) <-{ PtrOp }
          LocInfoE loc_144 (use{PtrOp} (LocInfoE loc_145 ("k"))) ;
        Return (VOID)
      ]> ∅)))
    )
  }
end code
end RefinedCExamples.tutorial.VerifyThis.t04_loops.generated_code
