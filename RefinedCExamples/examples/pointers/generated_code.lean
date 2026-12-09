import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.pointers.generated_code
/- Generated from [examples/pointers.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/pointers.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 14 4 14 14
  def loc_12 : location_info := LocationInfo file_1 14 11 14 13
  def loc_13 : location_info := LocationInfo file_1 14 11 14 13
  def loc_14 : location_info := LocationInfo file_1 14 12 14 13
  def loc_15 : location_info := LocationInfo file_1 14 12 14 13
  def loc_18 : location_info := LocationInfo file_1 19 4 19 18
  def loc_19 : location_info := LocationInfo file_1 20 4 20 32
  def loc_20 : location_info := LocationInfo file_1 21 4 21 26
  def loc_21 : location_info := LocationInfo file_1 22 4 22 23
  def loc_22 : location_info := LocationInfo file_1 22 11 22 21
  def loc_23 : location_info := LocationInfo file_1 22 11 22 16
  def loc_24 : location_info := LocationInfo file_1 22 11 22 16
  def loc_25 : location_info := LocationInfo file_1 22 20 22 21
  def loc_26 : location_info := LocationInfo file_1 21 11 21 24
  def loc_27 : location_info := LocationInfo file_1 21 11 21 16
  def loc_28 : location_info := LocationInfo file_1 21 11 21 16
  def loc_29 : location_info := LocationInfo file_1 21 20 21 24
  def loc_30 : location_info := LocationInfo file_1 21 20 21 24
  def loc_31 : location_info := LocationInfo file_1 20 15 20 31
  def loc_32 : location_info := LocationInfo file_1 20 15 20 23
  def loc_33 : location_info := LocationInfo file_1 20 15 20 23
  def loc_34 : location_info := LocationInfo file_1 20 24 20 30
  def loc_35 : location_info := LocationInfo file_1 20 25 20 30
  def loc_38 : location_info := LocationInfo file_1 19 16 19 17
  def loc_43 : location_info := LocationInfo file_1 29 4 29 19
  def loc_44 : location_info := LocationInfo file_1 30 4 30 11
  def loc_45 : location_info := LocationInfo file_1 31 4 31 24
  def loc_46 : location_info := LocationInfo file_1 31 11 31 22
  def loc_47 : location_info := LocationInfo file_1 31 11 31 13
  def loc_48 : location_info := LocationInfo file_1 31 11 31 13
  def loc_49 : location_info := LocationInfo file_1 31 12 31 13
  def loc_50 : location_info := LocationInfo file_1 31 12 31 13
  def loc_51 : location_info := LocationInfo file_1 31 17 31 22
  def loc_52 : location_info := LocationInfo file_1 31 17 31 22
  def loc_53 : location_info := LocationInfo file_1 30 4 30 6
  def loc_54 : location_info := LocationInfo file_1 30 5 30 6
  def loc_55 : location_info := LocationInfo file_1 30 5 30 6
  def loc_56 : location_info := LocationInfo file_1 30 9 30 10
  def loc_57 : location_info := LocationInfo file_1 29 16 29 18
  def loc_58 : location_info := LocationInfo file_1 29 16 29 18
  def loc_59 : location_info := LocationInfo file_1 29 17 29 18
  def loc_60 : location_info := LocationInfo file_1 29 17 29 18
  def loc_65 : location_info := LocationInfo file_1 36 4 36 23
  def loc_66 : location_info := LocationInfo file_1 37 4 37 11
  def loc_67 : location_info := LocationInfo file_1 38 4 38 13
  def loc_68 : location_info := LocationInfo file_1 39 4 45 5
  def loc_69 : location_info := LocationInfo file_1 39 10 42 5
  def loc_70 : location_info := LocationInfo file_1 40 8 40 20
  def loc_71 : location_info := LocationInfo file_1 41 8 41 19
  def loc_72 : location_info := LocationInfo file_1 41 8 41 13
  def loc_73 : location_info := LocationInfo file_1 41 16 41 18
  def loc_74 : location_info := LocationInfo file_1 41 16 41 18
  def loc_75 : location_info := LocationInfo file_1 41 17 41 18
  def loc_76 : location_info := LocationInfo file_1 41 17 41 18
  def loc_77 : location_info := LocationInfo file_1 40 8 40 13
  def loc_78 : location_info := LocationInfo file_1 40 16 40 19
  def loc_79 : location_info := LocationInfo file_1 40 16 40 19
  def loc_80 : location_info := LocationInfo file_1 42 11 45 5
  def loc_81 : location_info := LocationInfo file_1 43 8 43 19
  def loc_82 : location_info := LocationInfo file_1 44 8 44 20
  def loc_83 : location_info := LocationInfo file_1 44 8 44 13
  def loc_84 : location_info := LocationInfo file_1 44 16 44 19
  def loc_85 : location_info := LocationInfo file_1 44 16 44 19
  def loc_86 : location_info := LocationInfo file_1 43 8 43 13
  def loc_87 : location_info := LocationInfo file_1 43 16 43 18
  def loc_88 : location_info := LocationInfo file_1 43 16 43 18
  def loc_89 : location_info := LocationInfo file_1 43 17 43 18
  def loc_90 : location_info := LocationInfo file_1 43 17 43 18
  def loc_91 : location_info := LocationInfo file_1 39 7 39 8
  def loc_92 : location_info := LocationInfo file_1 39 7 39 8
  def loc_93 : location_info := LocationInfo file_1 38 4 38 5
  def loc_94 : location_info := LocationInfo file_1 38 8 38 12
  def loc_95 : location_info := LocationInfo file_1 38 9 38 12
  def loc_96 : location_info := LocationInfo file_1 36 14 36 15
  def loc_101 : location_info := LocationInfo file_1 51 4 51 17
  def loc_102 : location_info := LocationInfo file_1 52 4 52 11
  def loc_103 : location_info := LocationInfo file_1 53 4 53 11
  def loc_104 : location_info := LocationInfo file_1 54 4 60 5
  def loc_105 : location_info := LocationInfo file_1 54 10 57 5
  def loc_106 : location_info := LocationInfo file_1 55 8 55 12
  def loc_107 : location_info := LocationInfo file_1 56 8 56 12
  def loc_108 : location_info := LocationInfo file_1 56 8 56 11
  def loc_109 : location_info := LocationInfo file_1 56 8 56 11
  def loc_110 : location_info := LocationInfo file_1 56 9 56 11
  def loc_111 : location_info := LocationInfo file_1 56 9 56 11
  def loc_112 : location_info := LocationInfo file_1 55 8 55 11
  def loc_113 : location_info := LocationInfo file_1 55 8 55 11
  def loc_114 : location_info := LocationInfo file_1 55 9 55 11
  def loc_115 : location_info := LocationInfo file_1 55 9 55 11
  def loc_116 : location_info := LocationInfo file_1 57 11 60 5
  def loc_117 : location_info := LocationInfo file_1 58 8 58 12
  def loc_118 : location_info := LocationInfo file_1 59 8 59 12
  def loc_119 : location_info := LocationInfo file_1 59 8 59 11
  def loc_120 : location_info := LocationInfo file_1 59 8 59 11
  def loc_121 : location_info := LocationInfo file_1 59 9 59 11
  def loc_122 : location_info := LocationInfo file_1 59 9 59 11
  def loc_123 : location_info := LocationInfo file_1 58 8 58 11
  def loc_124 : location_info := LocationInfo file_1 58 8 58 11
  def loc_125 : location_info := LocationInfo file_1 58 9 58 11
  def loc_126 : location_info := LocationInfo file_1 58 9 58 11
  def loc_127 : location_info := LocationInfo file_1 54 7 54 8
  def loc_128 : location_info := LocationInfo file_1 54 7 54 8
  def loc_129 : location_info := LocationInfo file_1 53 4 53 6
  def loc_130 : location_info := LocationInfo file_1 53 9 53 10
  def loc_131 : location_info := LocationInfo file_1 53 9 53 10
  def loc_132 : location_info := LocationInfo file_1 52 4 52 6
  def loc_133 : location_info := LocationInfo file_1 52 9 52 10
  def loc_134 : location_info := LocationInfo file_1 52 9 52 10
  def loc_137 : location_info := LocationInfo file_1 66 4 66 13
  def loc_138 : location_info := LocationInfo file_1 67 4 67 12
  def loc_139 : location_info := LocationInfo file_1 68 4 74 5
  def loc_140 : location_info := LocationInfo file_1 68 10 71 5
  def loc_141 : location_info := LocationInfo file_1 69 8 69 13
  def loc_142 : location_info := LocationInfo file_1 70 8 70 11
  def loc_143 : location_info := LocationInfo file_1 70 8 70 10
  def loc_144 : location_info := LocationInfo file_1 70 8 70 10
  def loc_145 : location_info := LocationInfo file_1 70 9 70 10
  def loc_146 : location_info := LocationInfo file_1 70 9 70 10
  def loc_147 : location_info := LocationInfo file_1 69 8 69 12
  def loc_148 : location_info := LocationInfo file_1 69 8 69 12
  def loc_149 : location_info := LocationInfo file_1 69 9 69 12
  def loc_150 : location_info := LocationInfo file_1 69 9 69 12
  def loc_151 : location_info := LocationInfo file_1 69 10 69 12
  def loc_152 : location_info := LocationInfo file_1 69 10 69 12
  def loc_153 : location_info := LocationInfo file_1 71 11 74 5
  def loc_154 : location_info := LocationInfo file_1 72 8 72 11
  def loc_155 : location_info := LocationInfo file_1 73 8 73 13
  def loc_156 : location_info := LocationInfo file_1 73 8 73 12
  def loc_157 : location_info := LocationInfo file_1 73 8 73 12
  def loc_158 : location_info := LocationInfo file_1 73 9 73 12
  def loc_159 : location_info := LocationInfo file_1 73 9 73 12
  def loc_160 : location_info := LocationInfo file_1 73 10 73 12
  def loc_161 : location_info := LocationInfo file_1 73 10 73 12
  def loc_162 : location_info := LocationInfo file_1 72 8 72 10
  def loc_163 : location_info := LocationInfo file_1 72 8 72 10
  def loc_164 : location_info := LocationInfo file_1 72 9 72 10
  def loc_165 : location_info := LocationInfo file_1 72 9 72 10
  def loc_166 : location_info := LocationInfo file_1 68 7 68 8
  def loc_167 : location_info := LocationInfo file_1 68 7 68 8
  def loc_168 : location_info := LocationInfo file_1 67 4 67 6
  def loc_169 : location_info := LocationInfo file_1 67 9 67 11
  def loc_170 : location_info := LocationInfo file_1 67 10 67 11
  def loc_173 : location_info := LocationInfo file_1 81 2 81 11
  def loc_174 : location_info := LocationInfo file_1 81 9 81 10
  def loc_175 : location_info := LocationInfo file_1 81 9 81 10
  def loc_178 : location_info := LocationInfo file_1 86 2 86 12
  def loc_179 : location_info := LocationInfo file_1 87 2 87 41
  def loc_180 : location_info := LocationInfo file_1 87 9 87 39
  def loc_181 : location_info := LocationInfo file_1 87 9 87 34
  def loc_182 : location_info := LocationInfo file_1 87 9 87 34
  def loc_183 : location_info := LocationInfo file_1 87 10 87 34
  def loc_184 : location_info := LocationInfo file_1 87 17 87 34
  def loc_185 : location_info := LocationInfo file_1 87 17 87 23
  def loc_186 : location_info := LocationInfo file_1 87 17 87 23
  def loc_187 : location_info := LocationInfo file_1 87 24 87 26
  def loc_188 : location_info := LocationInfo file_1 87 25 87 26
  def loc_189 : location_info := LocationInfo file_1 87 28 87 33
  def loc_190 : location_info := LocationInfo file_1 87 28 87 29
  def loc_191 : location_info := LocationInfo file_1 87 32 87 33
  def loc_192 : location_info := LocationInfo file_1 87 38 87 39
  def loc_193 : location_info := LocationInfo file_1 86 10 86 11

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

  /- Definition of function [read_int]. -/
  def impl_read_int : function := {
    f_args := [
      ("a", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (LocInfoE loc_12 (use{IntOp i32} (LocInfoE loc_14 (!{PtrOp} (LocInfoE loc_15 ("a"))))))
      ]> ∅
    )
  }

  /- Definition of function [use_read_int]. -/
  def impl_use_read_int (global_read_int : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("local", it_layout i32),
      ("read", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "local" <-{ IntOp i32 } LocInfoE loc_38 (i2v 1 i32) ;
        "read" <-{ IntOp i32 }
          LocInfoE loc_31 (Call (LocInfoE loc_33 (global_read_int)) [ LocInfoE loc_34 (&(LocInfoE loc_35 ("local"))) ]) ;
        locinfo: loc_20 ;
        assert{IntOp i32}: (LocInfoE loc_26 ((LocInfoE loc_27 (use{IntOp i32} (LocInfoE loc_28 ("local")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_29 (use{IntOp i32} (LocInfoE loc_30 ("read")))))) ;
        locinfo: loc_21 ;
        assert{IntOp i32}: (LocInfoE loc_22 ((LocInfoE loc_23 (use{IntOp i32} (LocInfoE loc_24 ("local")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_25 (i2v 1 i32)))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [no_alias]. -/
  def impl_no_alias : function := {
    f_args := [
      ("a", void*),
      ("b", void*)
    ],
    f_local_vars := [
      ("old_b", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "old_b" <-{ IntOp i32 }
          LocInfoE loc_57 (use{IntOp i32} (LocInfoE loc_59 (!{PtrOp} (LocInfoE loc_60 ("b"))))) ;
        locinfo: loc_44 ;
        LocInfoE loc_54 (!{PtrOp} (LocInfoE loc_55 ("a"))) <-{ IntOp i32 }
          LocInfoE loc_56 (i2v 1 i32) ;
        locinfo: loc_45 ;
        assert{IntOp i32}: (LocInfoE loc_46 ((LocInfoE loc_47 (use{IntOp i32} (LocInfoE loc_49 (!{PtrOp} (LocInfoE loc_50 ("b")))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_51 (use{IntOp i32} (LocInfoE loc_52 ("old_b")))))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [local_vars]. -/
  def impl_local_vars : function := {
    f_args := [
      ("b", bool_layout)
    ],
    f_local_vars := [
      ("var", it_layout i32),
      ("dummy", it_layout i32),
      ("p", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "var" <-{ IntOp i32 } LocInfoE loc_96 (i2v 1 i32) ;
        locinfo: loc_67 ;
        LocInfoE loc_93 ("p") <-{ PtrOp }
          LocInfoE loc_94 (&(LocInfoE loc_95 ("var"))) ;
        locinfo: loc_91 ;
        if{BoolOp, none}: LocInfoE loc_91 (use{BoolOp} (LocInfoE loc_92 ("b")))
        then
        locinfo: loc_70 ;
          Goto "#1"
        else
        locinfo: loc_81 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_70 ;
        LocInfoE loc_77 ("dummy") <-{ IntOp i32 }
          LocInfoE loc_78 (use{IntOp i32} (LocInfoE loc_79 ("var"))) ;
        locinfo: loc_71 ;
        LocInfoE loc_72 ("dummy") <-{ IntOp i32 }
          LocInfoE loc_73 (use{IntOp i32} (LocInfoE loc_75 (!{PtrOp} (LocInfoE loc_76 ("p"))))) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_81 ;
        LocInfoE loc_86 ("dummy") <-{ IntOp i32 }
          LocInfoE loc_87 (use{IntOp i32} (LocInfoE loc_89 (!{PtrOp} (LocInfoE loc_90 ("p"))))) ;
        locinfo: loc_82 ;
        LocInfoE loc_83 ("dummy") <-{ IntOp i32 }
          LocInfoE loc_84 (use{IntOp i32} (LocInfoE loc_85 ("var"))) ;
        Return (VOID)
      ]> ∅))
    )
  }

  /- Definition of function [ptrs]. -/
  def impl_ptrs : function := {
    f_args := [
      ("b", bool_layout),
      ("p", void*)
    ],
    f_local_vars := [
      ("p1", void*),
      ("p2", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_102 ;
        LocInfoE loc_132 ("p1") <-{ PtrOp }
          LocInfoE loc_133 (use{PtrOp} (LocInfoE loc_134 ("p"))) ;
        locinfo: loc_103 ;
        LocInfoE loc_129 ("p2") <-{ PtrOp }
          LocInfoE loc_130 (use{PtrOp} (LocInfoE loc_131 ("p"))) ;
        locinfo: loc_127 ;
        if{BoolOp, none}: LocInfoE loc_127 (use{BoolOp} (LocInfoE loc_128 ("b")))
        then
        locinfo: loc_106 ;
          Goto "#1"
        else
        locinfo: loc_117 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_106 ;
        expr: (LocInfoE loc_112 (use{IntOp i32} (LocInfoE loc_114 (!{PtrOp} (LocInfoE loc_115 ("p1")))))) ;
        locinfo: loc_107 ;
        expr: (LocInfoE loc_108 (use{IntOp i32} (LocInfoE loc_110 (!{PtrOp} (LocInfoE loc_111 ("p2")))))) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_117 ;
        expr: (LocInfoE loc_123 (use{IntOp i32} (LocInfoE loc_125 (!{PtrOp} (LocInfoE loc_126 ("p2")))))) ;
        locinfo: loc_118 ;
        expr: (LocInfoE loc_119 (use{IntOp i32} (LocInfoE loc_121 (!{PtrOp} (LocInfoE loc_122 ("p1")))))) ;
        Return (VOID)
      ]> ∅))
    )
  }

  /- Definition of function [ptrs2]. -/
  def impl_ptrs2 : function := {
    f_args := [
      ("b", bool_layout),
      ("p", void*)
    ],
    f_local_vars := [
      ("p1", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_138 ;
        LocInfoE loc_168 ("p1") <-{ PtrOp }
          LocInfoE loc_169 (&(LocInfoE loc_170 ("p"))) ;
        locinfo: loc_166 ;
        if{BoolOp, none}: LocInfoE loc_166 (use{BoolOp} (LocInfoE loc_167 ("b")))
        then
        locinfo: loc_141 ;
          Goto "#1"
        else
        locinfo: loc_154 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_141 ;
        expr: (LocInfoE loc_147 (use{IntOp i32} (LocInfoE loc_149 (!{PtrOp} (LocInfoE loc_151 (!{PtrOp} (LocInfoE loc_152 ("p1")))))))) ;
        locinfo: loc_142 ;
        expr: (LocInfoE loc_143 (use{IntOp i32} (LocInfoE loc_145 (!{PtrOp} (LocInfoE loc_146 ("p")))))) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_154 ;
        expr: (LocInfoE loc_162 (use{IntOp i32} (LocInfoE loc_164 (!{PtrOp} (LocInfoE loc_165 ("p")))))) ;
        locinfo: loc_155 ;
        expr: (LocInfoE loc_156 (use{IntOp i32} (LocInfoE loc_158 (!{PtrOp} (LocInfoE loc_160 (!{PtrOp} (LocInfoE loc_161 ("p1")))))))) ;
        Return (VOID)
      ]> ∅))
    )
  }

  /- Definition of function [ptr_id]. -/
  def impl_ptr_id : function := {
    f_args := [
      ("p", void*),
      ("x", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_173 ;
        Return (LocInfoE loc_174 (use{PtrOp} (LocInfoE loc_175 ("p"))))
      ]> ∅
    )
  }

  /- Definition of function [ptr_id_test]. -/
  def impl_ptr_id_test (global_ptr_id : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("x", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "x" <-{ IntOp i32 } LocInfoE loc_193 (i2v 1 i32) ;
        locinfo: loc_179 ;
        assert{IntOp i32}: (LocInfoE loc_180 ((LocInfoE loc_181 (use{IntOp i32} (LocInfoE loc_183 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_184 (LValue (LocInfoE loc_184 (Call (LocInfoE loc_186 (global_ptr_id)) [ LocInfoE loc_187 (&(LocInfoE loc_188 ("x"))) ,
        LocInfoE loc_189 ((LocInfoE loc_190 (i2v 1 i32)) +{IntOp i32, IntOp i32} (LocInfoE loc_191 (i2v 1 i32))) ])))))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_192 (i2v 1 i32)))) ;
        Return (VOID)
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.pointers.generated_code
