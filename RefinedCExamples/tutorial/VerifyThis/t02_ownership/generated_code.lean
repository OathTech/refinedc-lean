import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_code
/- Generated from [tutorial/VerifyThis/t02_ownership.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "tutorial/VerifyThis/t02_ownership.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 51 2 55 3
  def loc_12 : location_info := LocationInfo file_1 51 27 53 3
  def loc_13 : location_info := LocationInfo file_1 52 4 52 11
  def loc_14 : location_info := LocationInfo file_1 52 4 52 6
  def loc_15 : location_info := LocationInfo file_1 52 5 52 6
  def loc_16 : location_info := LocationInfo file_1 52 5 52 6
  def loc_17 : location_info := LocationInfo file_1 52 9 52 10
  def loc_18 : location_info := LocationInfo file_1 52 9 52 10
  def loc_19 : location_info := LocationInfo file_1 53 9 55 3
  def loc_20 : location_info := LocationInfo file_1 54 4 54 27
  def loc_21 : location_info := LocationInfo file_1 54 4 54 10
  def loc_22 : location_info := LocationInfo file_1 54 4 54 10
  def loc_23 : location_info := LocationInfo file_1 54 11 54 22
  def loc_24 : location_info := LocationInfo file_1 54 12 54 22
  def loc_25 : location_info := LocationInfo file_1 54 12 54 16
  def loc_26 : location_info := LocationInfo file_1 54 12 54 16
  def loc_27 : location_info := LocationInfo file_1 54 14 54 15
  def loc_28 : location_info := LocationInfo file_1 54 14 54 15
  def loc_29 : location_info := LocationInfo file_1 54 24 54 25
  def loc_30 : location_info := LocationInfo file_1 54 24 54 25
  def loc_31 : location_info := LocationInfo file_1 51 5 51 25
  def loc_32 : location_info := LocationInfo file_1 51 5 51 7
  def loc_33 : location_info := LocationInfo file_1 51 5 51 7
  def loc_34 : location_info := LocationInfo file_1 51 6 51 7
  def loc_35 : location_info := LocationInfo file_1 51 6 51 7
  def loc_36 : location_info := LocationInfo file_1 51 11 51 25
  def loc_39 : location_info := LocationInfo file_1 62 2 62 62
  def loc_40 : location_info := LocationInfo file_1 63 2 63 17
  def loc_41 : location_info := LocationInfo file_1 63 18 63 47
  def loc_42 : location_info := LocationInfo file_1 64 2 64 62
  def loc_43 : location_info := LocationInfo file_1 65 2 65 17
  def loc_44 : location_info := LocationInfo file_1 65 18 65 47
  def loc_45 : location_info := LocationInfo file_1 67 2 67 24
  def loc_46 : location_info := LocationInfo file_1 68 2 70 3
  def loc_47 : location_info := LocationInfo file_1 68 30 70 3
  def loc_48 : location_info := LocationInfo file_1 68 2 70 3
  def loc_49 : location_info := LocationInfo file_1 68 5 68 28
  def loc_50 : location_info := LocationInfo file_1 68 5 68 10
  def loc_51 : location_info := LocationInfo file_1 68 5 68 10
  def loc_52 : location_info := LocationInfo file_1 68 14 68 28
  def loc_53 : location_info := LocationInfo file_1 67 2 67 8
  def loc_54 : location_info := LocationInfo file_1 67 2 67 8
  def loc_55 : location_info := LocationInfo file_1 67 9 67 15
  def loc_56 : location_info := LocationInfo file_1 67 10 67 15
  def loc_57 : location_info := LocationInfo file_1 67 17 67 22
  def loc_58 : location_info := LocationInfo file_1 67 17 67 22
  def loc_59 : location_info := LocationInfo file_1 65 18 65 29
  def loc_60 : location_info := LocationInfo file_1 65 18 65 23
  def loc_61 : location_info := LocationInfo file_1 65 18 65 23
  def loc_62 : location_info := LocationInfo file_1 65 32 65 46
  def loc_63 : location_info := LocationInfo file_1 65 2 65 12
  def loc_64 : location_info := LocationInfo file_1 65 2 65 7
  def loc_65 : location_info := LocationInfo file_1 65 2 65 7
  def loc_66 : location_info := LocationInfo file_1 65 15 65 16
  def loc_67 : location_info := LocationInfo file_1 64 29 64 61
  def loc_68 : location_info := LocationInfo file_1 64 29 64 35
  def loc_69 : location_info := LocationInfo file_1 64 29 64 35
  def loc_70 : location_info := LocationInfo file_1 64 36 64 60
  def loc_73 : location_info := LocationInfo file_1 63 18 63 29
  def loc_74 : location_info := LocationInfo file_1 63 18 63 23
  def loc_75 : location_info := LocationInfo file_1 63 18 63 23
  def loc_76 : location_info := LocationInfo file_1 63 32 63 46
  def loc_77 : location_info := LocationInfo file_1 63 2 63 12
  def loc_78 : location_info := LocationInfo file_1 63 2 63 7
  def loc_79 : location_info := LocationInfo file_1 63 2 63 7
  def loc_80 : location_info := LocationInfo file_1 63 15 63 16
  def loc_81 : location_info := LocationInfo file_1 62 29 62 61
  def loc_82 : location_info := LocationInfo file_1 62 29 62 35
  def loc_83 : location_info := LocationInfo file_1 62 29 62 35
  def loc_84 : location_info := LocationInfo file_1 62 36 62 60
  def loc_89 : location_info := LocationInfo file_1 83 2 87 3
  def loc_90 : location_info := LocationInfo file_1 83 27 85 3
  def loc_91 : location_info := LocationInfo file_1 84 4 84 11
  def loc_92 : location_info := LocationInfo file_1 84 4 84 6
  def loc_93 : location_info := LocationInfo file_1 84 5 84 6
  def loc_94 : location_info := LocationInfo file_1 84 5 84 6
  def loc_95 : location_info := LocationInfo file_1 84 9 84 10
  def loc_96 : location_info := LocationInfo file_1 84 9 84 10
  def loc_97 : location_info := LocationInfo file_1 85 9 87 3
  def loc_98 : location_info := LocationInfo file_1 86 4 86 29
  def loc_99 : location_info := LocationInfo file_1 86 4 86 12
  def loc_100 : location_info := LocationInfo file_1 86 4 86 12
  def loc_101 : location_info := LocationInfo file_1 86 13 86 24
  def loc_102 : location_info := LocationInfo file_1 86 14 86 24
  def loc_103 : location_info := LocationInfo file_1 86 14 86 18
  def loc_104 : location_info := LocationInfo file_1 86 14 86 18
  def loc_105 : location_info := LocationInfo file_1 86 16 86 17
  def loc_106 : location_info := LocationInfo file_1 86 16 86 17
  def loc_107 : location_info := LocationInfo file_1 86 26 86 27
  def loc_108 : location_info := LocationInfo file_1 86 26 86 27
  def loc_109 : location_info := LocationInfo file_1 83 5 83 25
  def loc_110 : location_info := LocationInfo file_1 83 5 83 7
  def loc_111 : location_info := LocationInfo file_1 83 5 83 7
  def loc_112 : location_info := LocationInfo file_1 83 6 83 7
  def loc_113 : location_info := LocationInfo file_1 83 6 83 7
  def loc_114 : location_info := LocationInfo file_1 83 11 83 25
  def loc_117 : location_info := LocationInfo file_1 94 2 94 62
  def loc_118 : location_info := LocationInfo file_1 95 2 95 17
  def loc_119 : location_info := LocationInfo file_1 95 18 95 47
  def loc_120 : location_info := LocationInfo file_1 96 2 96 62
  def loc_121 : location_info := LocationInfo file_1 97 2 97 17
  def loc_122 : location_info := LocationInfo file_1 97 18 97 47
  def loc_123 : location_info := LocationInfo file_1 99 2 99 26
  def loc_124 : location_info := LocationInfo file_1 100 2 102 3
  def loc_125 : location_info := LocationInfo file_1 100 30 102 3
  def loc_126 : location_info := LocationInfo file_1 100 2 102 3
  def loc_127 : location_info := LocationInfo file_1 100 5 100 28
  def loc_128 : location_info := LocationInfo file_1 100 5 100 10
  def loc_129 : location_info := LocationInfo file_1 100 5 100 10
  def loc_130 : location_info := LocationInfo file_1 100 14 100 28
  def loc_131 : location_info := LocationInfo file_1 99 2 99 10
  def loc_132 : location_info := LocationInfo file_1 99 2 99 10
  def loc_133 : location_info := LocationInfo file_1 99 11 99 17
  def loc_134 : location_info := LocationInfo file_1 99 12 99 17
  def loc_135 : location_info := LocationInfo file_1 99 19 99 24
  def loc_136 : location_info := LocationInfo file_1 99 19 99 24
  def loc_137 : location_info := LocationInfo file_1 97 18 97 29
  def loc_138 : location_info := LocationInfo file_1 97 18 97 23
  def loc_139 : location_info := LocationInfo file_1 97 18 97 23
  def loc_140 : location_info := LocationInfo file_1 97 32 97 46
  def loc_141 : location_info := LocationInfo file_1 97 2 97 12
  def loc_142 : location_info := LocationInfo file_1 97 2 97 7
  def loc_143 : location_info := LocationInfo file_1 97 2 97 7
  def loc_144 : location_info := LocationInfo file_1 97 15 97 16
  def loc_145 : location_info := LocationInfo file_1 96 29 96 61
  def loc_146 : location_info := LocationInfo file_1 96 29 96 35
  def loc_147 : location_info := LocationInfo file_1 96 29 96 35
  def loc_148 : location_info := LocationInfo file_1 96 36 96 60
  def loc_151 : location_info := LocationInfo file_1 95 18 95 29
  def loc_152 : location_info := LocationInfo file_1 95 18 95 23
  def loc_153 : location_info := LocationInfo file_1 95 18 95 23
  def loc_154 : location_info := LocationInfo file_1 95 32 95 46
  def loc_155 : location_info := LocationInfo file_1 95 2 95 12
  def loc_156 : location_info := LocationInfo file_1 95 2 95 7
  def loc_157 : location_info := LocationInfo file_1 95 2 95 7
  def loc_158 : location_info := LocationInfo file_1 95 15 95 16
  def loc_159 : location_info := LocationInfo file_1 94 29 94 61
  def loc_160 : location_info := LocationInfo file_1 94 29 94 35
  def loc_161 : location_info := LocationInfo file_1 94 29 94 35
  def loc_162 : location_info := LocationInfo file_1 94 36 94 60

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
        locinfo: loc_31 ;
        if{IntOp i32, none}: LocInfoE loc_31 ((LocInfoE loc_32 (use{PtrOp} (LocInfoE loc_34 (!{PtrOp} (LocInfoE loc_35 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_36 (NULL)))
        then
        locinfo: loc_13 ;
          Goto "#1"
        else
        locinfo: loc_20 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_13 ;
        LocInfoE loc_15 (!{PtrOp} (LocInfoE loc_16 ("l"))) <-{ PtrOp }
          LocInfoE loc_17 (use{PtrOp} (LocInfoE loc_18 ("k"))) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_20 ;
        expr: (LocInfoE loc_20 (Call (LocInfoE loc_22 (global_append)) [ LocInfoE loc_23 (&(LocInfoE loc_24 ((LocInfoE loc_25 (!{PtrOp} (LocInfoE loc_27 (!{PtrOp} (LocInfoE loc_28 ("l")))))) at{struct_list_node} "next"))) ,
        LocInfoE loc_29 (use{PtrOp} (LocInfoE loc_30 ("k"))) ])) ;
        Return (VOID)
      ]> ∅))
    )
  }

  /- Definition of function [test]. -/
  def impl_test (global_append global_talloc : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("node1", void*),
      ("node2", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "node1" <-{ PtrOp }
          LocInfoE loc_81 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_81 (Call (LocInfoE loc_83 (global_talloc)) [ LocInfoE loc_84 (i2v (layout_of struct_list_node).ly_size size_t) ]))) ;
        locinfo: loc_40 ;
        LocInfoE loc_77 ((LocInfoE loc_78 (!{PtrOp} (LocInfoE loc_79 ("node1")))) at{struct_list_node} "val") <-{ IntOp i32 }
          LocInfoE loc_80 (i2v 1 i32) ;
        locinfo: loc_41 ;
        LocInfoE loc_73 ((LocInfoE loc_74 (!{PtrOp} (LocInfoE loc_75 ("node1")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_76 (NULL) ;
        "node2" <-{ PtrOp }
          LocInfoE loc_67 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_67 (Call (LocInfoE loc_69 (global_talloc)) [ LocInfoE loc_70 (i2v (layout_of struct_list_node).ly_size size_t) ]))) ;
        locinfo: loc_43 ;
        LocInfoE loc_63 ((LocInfoE loc_64 (!{PtrOp} (LocInfoE loc_65 ("node2")))) at{struct_list_node} "val") <-{ IntOp i32 }
          LocInfoE loc_66 (i2v 2 i32) ;
        locinfo: loc_44 ;
        LocInfoE loc_59 ((LocInfoE loc_60 (!{PtrOp} (LocInfoE loc_61 ("node2")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_62 (NULL) ;
        locinfo: loc_45 ;
        expr: (LocInfoE loc_45 (Call (LocInfoE loc_54 (global_append)) [ LocInfoE loc_55 (&(LocInfoE loc_56 ("node1"))) ,
        LocInfoE loc_57 (use{PtrOp} (LocInfoE loc_58 ("node2"))) ])) ;
        locinfo: loc_49 ;
        if{IntOp i32, none}: LocInfoE loc_49 ((LocInfoE loc_50 (use{PtrOp} (LocInfoE loc_51 ("node1")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_52 (NULL)))
        then
        Goto "#1"
        else
        Goto "#2"
      ]> (
      <[ "#1" :=
        Return (VOID)
      ]> (
      <[ "#2" :=
        Return (VOID)
      ]> ∅))
    )
  }

  /- Definition of function [append_2]. -/
  def impl_append_2 (global_append_2 : loc): function := {
    f_args := [
      ("l", void*),
      ("k", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_109 ;
        if{IntOp i32, none}: LocInfoE loc_109 ((LocInfoE loc_110 (use{PtrOp} (LocInfoE loc_112 (!{PtrOp} (LocInfoE loc_113 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_114 (NULL)))
        then
        locinfo: loc_91 ;
          Goto "#1"
        else
        locinfo: loc_98 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_91 ;
        LocInfoE loc_93 (!{PtrOp} (LocInfoE loc_94 ("l"))) <-{ PtrOp }
          LocInfoE loc_95 (use{PtrOp} (LocInfoE loc_96 ("k"))) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_98 ;
        expr: (LocInfoE loc_98 (Call (LocInfoE loc_100 (global_append_2)) [ LocInfoE loc_101 (&(LocInfoE loc_102 ((LocInfoE loc_103 (!{PtrOp} (LocInfoE loc_105 (!{PtrOp} (LocInfoE loc_106 ("l")))))) at{struct_list_node} "next"))) ,
        LocInfoE loc_107 (use{PtrOp} (LocInfoE loc_108 ("k"))) ])) ;
        Return (VOID)
      ]> ∅))
    )
  }

  /- Definition of function [test_2]. -/
  def impl_test_2 (global_append_2 global_talloc : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("node1", void*),
      ("node2", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "node1" <-{ PtrOp }
          LocInfoE loc_159 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_159 (Call (LocInfoE loc_161 (global_talloc)) [ LocInfoE loc_162 (i2v (layout_of struct_list_node).ly_size size_t) ]))) ;
        locinfo: loc_118 ;
        LocInfoE loc_155 ((LocInfoE loc_156 (!{PtrOp} (LocInfoE loc_157 ("node1")))) at{struct_list_node} "val") <-{ IntOp i32 }
          LocInfoE loc_158 (i2v 1 i32) ;
        locinfo: loc_119 ;
        LocInfoE loc_151 ((LocInfoE loc_152 (!{PtrOp} (LocInfoE loc_153 ("node1")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_154 (NULL) ;
        "node2" <-{ PtrOp }
          LocInfoE loc_145 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_145 (Call (LocInfoE loc_147 (global_talloc)) [ LocInfoE loc_148 (i2v (layout_of struct_list_node).ly_size size_t) ]))) ;
        locinfo: loc_121 ;
        LocInfoE loc_141 ((LocInfoE loc_142 (!{PtrOp} (LocInfoE loc_143 ("node2")))) at{struct_list_node} "val") <-{ IntOp i32 }
          LocInfoE loc_144 (i2v 2 i32) ;
        locinfo: loc_122 ;
        LocInfoE loc_137 ((LocInfoE loc_138 (!{PtrOp} (LocInfoE loc_139 ("node2")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_140 (NULL) ;
        locinfo: loc_123 ;
        expr: (LocInfoE loc_123 (Call (LocInfoE loc_132 (global_append_2)) [ LocInfoE loc_133 (&(LocInfoE loc_134 ("node1"))) ,
        LocInfoE loc_135 (use{PtrOp} (LocInfoE loc_136 ("node2"))) ])) ;
        locinfo: loc_127 ;
        if{IntOp i32, none}: LocInfoE loc_127 ((LocInfoE loc_128 (use{PtrOp} (LocInfoE loc_129 ("node1")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_130 (NULL)))
        then
        Goto "#1"
        else
        Goto "#2"
      ]> (
      <[ "#1" :=
        Return (VOID)
      ]> (
      <[ "#2" :=
        Return (VOID)
      ]> ∅))
    )
  }
end code
end RefinedCExamples.tutorial.VerifyThis.t02_ownership.generated_code
