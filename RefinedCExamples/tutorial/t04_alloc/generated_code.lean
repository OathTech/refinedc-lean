import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t04_alloc.generated_code
/- Generated from [tutorial/t04_alloc.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "tutorial/t04_alloc.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 28 2 57 3
  def loc_12 : location_info := LocationInfo file_1 28 11 57 3
  def loc_13 : location_info := LocationInfo file_1 29 4 29 35
  def loc_14 : location_info := LocationInfo file_1 30 4 30 53
  def loc_15 : location_info := LocationInfo file_1 30 53 30 36
  def loc_16 : location_info := LocationInfo file_1 33 4 33 48
  def loc_17 : location_info := LocationInfo file_1 38 4 54 5
  def loc_18 : location_info := LocationInfo file_1 56 4 56 37
  def loc_19 : location_info := LocationInfo file_1 56 4 56 13
  def loc_20 : location_info := LocationInfo file_1 56 4 56 13
  def loc_21 : location_info := LocationInfo file_1 56 14 56 35
  def loc_22 : location_info := LocationInfo file_1 56 15 56 35
  def loc_23 : location_info := LocationInfo file_1 56 15 56 30
  def loc_24 : location_info := LocationInfo file_1 38 35 54 5
  def loc_25 : location_info := LocationInfo file_1 39 6 39 32
  def loc_26 : location_info := LocationInfo file_1 41 6 45 7
  def loc_27 : location_info := LocationInfo file_1 46 6 51 7
  def loc_28 : location_info := LocationInfo file_1 53 6 53 24
  def loc_29 : location_info := LocationInfo file_1 53 6 53 10
  def loc_30 : location_info := LocationInfo file_1 53 13 53 23
  def loc_31 : location_info := LocationInfo file_1 53 14 53 23
  def loc_32 : location_info := LocationInfo file_1 53 14 53 17
  def loc_33 : location_info := LocationInfo file_1 53 14 53 17
  def loc_34 : location_info := LocationInfo file_1 46 57 51 7
  def loc_35 : location_info := LocationInfo file_1 47 8 47 26
  def loc_36 : location_info := LocationInfo file_1 48 8 48 54
  def loc_37 : location_info := LocationInfo file_1 49 8 49 41
  def loc_38 : location_info := LocationInfo file_1 50 8 50 19
  def loc_39 : location_info := LocationInfo file_1 50 15 50 18
  def loc_40 : location_info := LocationInfo file_1 50 15 50 18
  def loc_41 : location_info := LocationInfo file_1 49 8 49 17
  def loc_42 : location_info := LocationInfo file_1 49 8 49 17
  def loc_43 : location_info := LocationInfo file_1 49 18 49 39
  def loc_44 : location_info := LocationInfo file_1 49 19 49 39
  def loc_45 : location_info := LocationInfo file_1 49 19 49 34
  def loc_46 : location_info := LocationInfo file_1 48 20 48 53
  def loc_47 : location_info := LocationInfo file_1 48 21 48 40
  def loc_48 : location_info := LocationInfo file_1 48 37 48 40
  def loc_49 : location_info := LocationInfo file_1 48 37 48 40
  def loc_50 : location_info := LocationInfo file_1 48 43 48 52
  def loc_51 : location_info := LocationInfo file_1 48 43 48 52
  def loc_52 : location_info := LocationInfo file_1 48 43 48 46
  def loc_53 : location_info := LocationInfo file_1 48 43 48 46
  def loc_56 : location_info := LocationInfo file_1 47 8 47 17
  def loc_57 : location_info := LocationInfo file_1 47 8 47 11
  def loc_58 : location_info := LocationInfo file_1 47 8 47 11
  def loc_59 : location_info := LocationInfo file_1 47 8 47 26
  def loc_60 : location_info := LocationInfo file_1 47 8 47 26
  def loc_61 : location_info := LocationInfo file_1 47 8 47 17
  def loc_62 : location_info := LocationInfo file_1 47 8 47 11
  def loc_63 : location_info := LocationInfo file_1 47 8 47 11
  def loc_64 : location_info := LocationInfo file_1 47 21 47 25
  def loc_65 : location_info := LocationInfo file_1 47 21 47 25
  def loc_66 : location_info := LocationInfo file_1 46 6 51 7
  def loc_67 : location_info := LocationInfo file_1 46 9 46 55
  def loc_68 : location_info := LocationInfo file_1 46 9 46 18
  def loc_69 : location_info := LocationInfo file_1 46 9 46 18
  def loc_70 : location_info := LocationInfo file_1 46 9 46 12
  def loc_71 : location_info := LocationInfo file_1 46 9 46 12
  def loc_72 : location_info := LocationInfo file_1 46 22 46 55
  def loc_73 : location_info := LocationInfo file_1 46 22 46 26
  def loc_74 : location_info := LocationInfo file_1 46 22 46 26
  def loc_75 : location_info := LocationInfo file_1 46 29 46 55
  def loc_76 : location_info := LocationInfo file_1 41 28 45 7
  def loc_77 : location_info := LocationInfo file_1 42 8 42 26
  def loc_78 : location_info := LocationInfo file_1 43 8 43 41
  def loc_79 : location_info := LocationInfo file_1 44 8 44 19
  def loc_80 : location_info := LocationInfo file_1 44 15 44 18
  def loc_81 : location_info := LocationInfo file_1 44 15 44 18
  def loc_82 : location_info := LocationInfo file_1 43 8 43 17
  def loc_83 : location_info := LocationInfo file_1 43 8 43 17
  def loc_84 : location_info := LocationInfo file_1 43 18 43 39
  def loc_85 : location_info := LocationInfo file_1 43 19 43 39
  def loc_86 : location_info := LocationInfo file_1 43 19 43 34
  def loc_87 : location_info := LocationInfo file_1 42 8 42 13
  def loc_88 : location_info := LocationInfo file_1 42 9 42 13
  def loc_89 : location_info := LocationInfo file_1 42 9 42 13
  def loc_90 : location_info := LocationInfo file_1 42 16 42 25
  def loc_91 : location_info := LocationInfo file_1 42 16 42 25
  def loc_92 : location_info := LocationInfo file_1 42 16 42 19
  def loc_93 : location_info := LocationInfo file_1 42 16 42 19
  def loc_94 : location_info := LocationInfo file_1 41 6 45 7
  def loc_95 : location_info := LocationInfo file_1 41 9 41 26
  def loc_96 : location_info := LocationInfo file_1 41 9 41 18
  def loc_97 : location_info := LocationInfo file_1 41 9 41 18
  def loc_98 : location_info := LocationInfo file_1 41 9 41 12
  def loc_99 : location_info := LocationInfo file_1 41 9 41 12
  def loc_100 : location_info := LocationInfo file_1 41 22 41 26
  def loc_101 : location_info := LocationInfo file_1 41 22 41 26
  def loc_102 : location_info := LocationInfo file_1 39 26 39 31
  def loc_103 : location_info := LocationInfo file_1 39 26 39 31
  def loc_104 : location_info := LocationInfo file_1 39 27 39 31
  def loc_105 : location_info := LocationInfo file_1 39 27 39 31
  def loc_108 : location_info := LocationInfo file_1 38 10 38 33
  def loc_109 : location_info := LocationInfo file_1 38 10 38 15
  def loc_110 : location_info := LocationInfo file_1 38 10 38 15
  def loc_111 : location_info := LocationInfo file_1 38 11 38 15
  def loc_112 : location_info := LocationInfo file_1 38 11 38 15
  def loc_113 : location_info := LocationInfo file_1 38 19 38 33
  def loc_114 : location_info := LocationInfo file_1 33 26 33 47
  def loc_115 : location_info := LocationInfo file_1 33 27 33 47
  def loc_116 : location_info := LocationInfo file_1 33 27 33 42
  def loc_119 : location_info := LocationInfo file_1 30 29 30 52
  def loc_120 : location_info := LocationInfo file_1 30 30 30 52
  def loc_121 : location_info := LocationInfo file_1 30 31 30 46
  def loc_122 : location_info := LocationInfo file_1 29 4 29 11
  def loc_123 : location_info := LocationInfo file_1 29 4 29 11
  def loc_124 : location_info := LocationInfo file_1 29 12 29 33
  def loc_125 : location_info := LocationInfo file_1 29 13 29 33
  def loc_126 : location_info := LocationInfo file_1 29 13 29 28
  def loc_127 : location_info := LocationInfo file_1 28 8 28 9
  def loc_130 : location_info := LocationInfo file_1 62 2 65 3
  def loc_131 : location_info := LocationInfo file_1 67 2 67 34
  def loc_132 : location_info := LocationInfo file_1 68 2 68 21
  def loc_133 : location_info := LocationInfo file_1 70 2 70 33
  def loc_134 : location_info := LocationInfo file_1 71 2 71 51
  def loc_135 : location_info := LocationInfo file_1 71 51 71 34
  def loc_136 : location_info := LocationInfo file_1 73 2 73 37
  def loc_137 : location_info := LocationInfo file_1 74 2 74 31
  def loc_138 : location_info := LocationInfo file_1 76 2 76 35
  def loc_139 : location_info := LocationInfo file_1 76 2 76 11
  def loc_140 : location_info := LocationInfo file_1 76 2 76 11
  def loc_141 : location_info := LocationInfo file_1 76 12 76 33
  def loc_142 : location_info := LocationInfo file_1 76 13 76 33
  def loc_143 : location_info := LocationInfo file_1 76 13 76 28
  def loc_144 : location_info := LocationInfo file_1 74 2 74 22
  def loc_145 : location_info := LocationInfo file_1 74 2 74 17
  def loc_146 : location_info := LocationInfo file_1 74 25 74 30
  def loc_147 : location_info := LocationInfo file_1 74 25 74 30
  def loc_148 : location_info := LocationInfo file_1 73 2 73 13
  def loc_149 : location_info := LocationInfo file_1 73 2 73 7
  def loc_150 : location_info := LocationInfo file_1 73 2 73 7
  def loc_151 : location_info := LocationInfo file_1 73 16 73 36
  def loc_152 : location_info := LocationInfo file_1 73 16 73 36
  def loc_153 : location_info := LocationInfo file_1 73 16 73 31
  def loc_154 : location_info := LocationInfo file_1 71 27 71 50
  def loc_155 : location_info := LocationInfo file_1 71 28 71 50
  def loc_156 : location_info := LocationInfo file_1 71 29 71 44
  def loc_157 : location_info := LocationInfo file_1 70 2 70 9
  def loc_158 : location_info := LocationInfo file_1 70 2 70 9
  def loc_159 : location_info := LocationInfo file_1 70 10 70 31
  def loc_160 : location_info := LocationInfo file_1 70 11 70 31
  def loc_161 : location_info := LocationInfo file_1 70 11 70 26
  def loc_162 : location_info := LocationInfo file_1 68 2 68 13
  def loc_163 : location_info := LocationInfo file_1 68 2 68 7
  def loc_164 : location_info := LocationInfo file_1 68 2 68 7
  def loc_165 : location_info := LocationInfo file_1 68 16 68 20
  def loc_166 : location_info := LocationInfo file_1 68 16 68 20
  def loc_167 : location_info := LocationInfo file_1 67 30 67 33
  def loc_168 : location_info := LocationInfo file_1 67 30 67 33
  def loc_171 : location_info := LocationInfo file_1 62 41 65 3
  def loc_172 : location_info := LocationInfo file_1 64 4 64 11
  def loc_174 : location_info := LocationInfo file_1 62 2 65 3
  def loc_175 : location_info := LocationInfo file_1 62 6 62 39
  def loc_176 : location_info := LocationInfo file_1 62 6 62 10
  def loc_177 : location_info := LocationInfo file_1 62 6 62 10
  def loc_178 : location_info := LocationInfo file_1 62 13 62 39
  def loc_181 : location_info := LocationInfo file_1 93 2 93 26
  def loc_182 : location_info := LocationInfo file_1 93 9 93 25
  def loc_183 : location_info := LocationInfo file_1 93 9 93 15
  def loc_184 : location_info := LocationInfo file_1 93 9 93 15
  def loc_185 : location_info := LocationInfo file_1 93 16 93 24
  def loc_186 : location_info := LocationInfo file_1 93 16 93 17
  def loc_187 : location_info := LocationInfo file_1 93 16 93 17
  def loc_188 : location_info := LocationInfo file_1 93 20 93 24
  def loc_189 : location_info := LocationInfo file_1 93 20 93 24
  def loc_192 : location_info := LocationInfo file_1 99 2 99 23
  def loc_193 : location_info := LocationInfo file_1 99 2 99 7
  def loc_194 : location_info := LocationInfo file_1 99 2 99 7
  def loc_195 : location_info := LocationInfo file_1 99 8 99 16
  def loc_196 : location_info := LocationInfo file_1 99 8 99 9
  def loc_197 : location_info := LocationInfo file_1 99 8 99 9
  def loc_198 : location_info := LocationInfo file_1 99 12 99 16
  def loc_199 : location_info := LocationInfo file_1 99 12 99 16
  def loc_200 : location_info := LocationInfo file_1 99 18 99 21
  def loc_201 : location_info := LocationInfo file_1 99 18 99 21
  def loc_204 : location_info := LocationInfo file_1 80 2 80 33
  def loc_205 : location_info := LocationInfo file_1 81 2 81 40
  def loc_206 : location_info := LocationInfo file_1 81 2 81 22
  def loc_207 : location_info := LocationInfo file_1 81 2 81 17
  def loc_208 : location_info := LocationInfo file_1 81 25 81 39
  def loc_209 : location_info := LocationInfo file_1 80 2 80 9
  def loc_210 : location_info := LocationInfo file_1 80 2 80 9
  def loc_211 : location_info := LocationInfo file_1 80 10 80 31
  def loc_212 : location_info := LocationInfo file_1 80 11 80 31
  def loc_213 : location_info := LocationInfo file_1 80 11 80 26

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

  /- Definition of function [talloc]. -/
  def impl_talloc (global_allocator_state global_sl_lock global_sl_unlock : loc): function := {
    f_args := [
      ("size", it_layout size_t)
    ],
    f_local_vars := [
      ("prev", void*),
      ("cur", void*),
      ("ret", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_127 ;
        if{IntOp i32, none}: LocInfoE loc_127 (i2v 1 i32)
        then
        locinfo: loc_13 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#10" :=
        locinfo: loc_28 ;
        Goto "#8"
      ]> (
      <[ "#11" :=
        locinfo: loc_77 ;
        LocInfoE loc_88 (!{PtrOp} (LocInfoE loc_89 ("prev"))) <-{ PtrOp }
          LocInfoE loc_90 (use{PtrOp} (LocInfoE loc_91 ((LocInfoE loc_92 (!{PtrOp} (LocInfoE loc_93 ("cur")))) at{struct_alloc_entry} "next"))) ;
        locinfo: loc_78 ;
        expr: (LocInfoE loc_78 (Call (LocInfoE loc_83 (global_sl_unlock)) [ LocInfoE loc_84 (&(LocInfoE loc_85 ((LocInfoE loc_86 (global_allocator_state)) at{struct_alloc_state} "lock"))) ])) ;
        locinfo: loc_79 ;
        Return (LocInfoE loc_80 (use{PtrOp} (LocInfoE loc_81 ("cur"))))
      ]> (
      <[ "#12" :=
        locinfo: loc_67 ;
        Goto "#7"
      ]> (
      <[ "#2" :=
        locinfo: loc_13 ;
        expr: (LocInfoE loc_13 (Call (LocInfoE loc_123 (global_sl_lock)) [ LocInfoE loc_124 (&(LocInfoE loc_125 ((LocInfoE loc_126 (global_allocator_state)) at{struct_alloc_state} "lock"))) ])) ;
        locinfo: loc_14 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_119 (&(LocInfoE loc_120 ((LocInfoE loc_121 (global_allocator_state)) at{struct_alloc_state} "data")))) ;
        "prev" <-{ PtrOp }
          LocInfoE loc_114 (&(LocInfoE loc_115 ((LocInfoE loc_116 (global_allocator_state)) at{struct_alloc_state} "data"))) ;
        locinfo: loc_17 ;
        Goto "#4"
      ]> (
      <[ "#3" :=
        Return (VOID)
      ]> (
      <[ "#4" :=
        locinfo: loc_108 ;
        if{IntOp i32, none}: LocInfoE loc_108 ((LocInfoE loc_109 (use{PtrOp} (LocInfoE loc_111 (!{PtrOp} (LocInfoE loc_112 ("prev")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_113 (NULL)))
        then
        Goto "#5"
        else
        locinfo: loc_18 ;
          Goto "#6"
      ]> (
      <[ "#5" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_102 (use{PtrOp} (LocInfoE loc_104 (!{PtrOp} (LocInfoE loc_105 ("prev"))))) ;
        locinfo: loc_95 ;
        if{IntOp i32, some "#7"}: LocInfoE loc_95 ((LocInfoE loc_96 (use{IntOp size_t} (LocInfoE loc_97 ((LocInfoE loc_98 (!{PtrOp} (LocInfoE loc_99 ("cur")))) at{struct_alloc_entry} "size")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_100 (use{IntOp size_t} (LocInfoE loc_101 ("size")))))
        then
        locinfo: loc_77 ;
          Goto "#11"
        else
        locinfo: loc_67 ;
          Goto "#12"
      ]> (
      <[ "#6" :=
        locinfo: loc_18 ;
        expr: (LocInfoE loc_18 (Call (LocInfoE loc_20 (global_sl_unlock)) [ LocInfoE loc_21 (&(LocInfoE loc_22 ((LocInfoE loc_23 (global_allocator_state)) at{struct_alloc_state} "lock"))) ])) ;
        locinfo: loc_11 ;
        Goto "#1"
      ]> (
      <[ "#7" :=
        locinfo: loc_67 ;
        if{IntOp i32, some "#8"}: LocInfoE loc_67 ((LocInfoE loc_68 (use{IntOp size_t} (LocInfoE loc_69 ((LocInfoE loc_70 (!{PtrOp} (LocInfoE loc_71 ("cur")))) at{struct_alloc_entry} "size")))) ≥{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_72 ((LocInfoE loc_73 (use{IntOp size_t} (LocInfoE loc_74 ("size")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_75 (i2v (layout_of struct_alloc_entry).ly_size size_t)))))
        then
        locinfo: loc_35 ;
          Goto "#9"
        else
        locinfo: loc_28 ;
          Goto "#10"
      ]> (
      <[ "#8" :=
        locinfo: loc_28 ;
        LocInfoE loc_29 ("prev") <-{ PtrOp }
          LocInfoE loc_30 (&(LocInfoE loc_31 ((LocInfoE loc_32 (!{PtrOp} (LocInfoE loc_33 ("cur")))) at{struct_alloc_entry} "next"))) ;
        locinfo: loc_17 ;
        Goto "#4"
      ]> (
      <[ "#9" :=
        locinfo: loc_35 ;
        LocInfoE loc_56 ((LocInfoE loc_57 (!{PtrOp} (LocInfoE loc_58 ("cur")))) at{struct_alloc_entry} "size") <-{ IntOp size_t }
          LocInfoE loc_59 ((LocInfoE loc_60 (use{IntOp size_t} (LocInfoE loc_61 ((LocInfoE loc_62 (!{PtrOp} (LocInfoE loc_63 ("cur")))) at{struct_alloc_entry} "size")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_64 (use{IntOp size_t} (LocInfoE loc_65 ("size"))))) ;
        "ret" <-{ PtrOp }
          LocInfoE loc_46 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_46 ((LocInfoE loc_47 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_48 (use{PtrOp} (LocInfoE loc_49 ("cur")))))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_50 (use{IntOp size_t} (LocInfoE loc_51 ((LocInfoE loc_52 (!{PtrOp} (LocInfoE loc_53 ("cur")))) at{struct_alloc_entry} "size"))))))) ;
        locinfo: loc_37 ;
        expr: (LocInfoE loc_37 (Call (LocInfoE loc_42 (global_sl_unlock)) [ LocInfoE loc_43 (&(LocInfoE loc_44 ((LocInfoE loc_45 (global_allocator_state)) at{struct_alloc_state} "lock"))) ])) ;
        locinfo: loc_38 ;
        Return (LocInfoE loc_39 (use{PtrOp} (LocInfoE loc_40 ("ret"))))
      ]> ∅))))))))))))
    )
  }

  /- Definition of function [tfree]. -/
  def impl_tfree (global_allocator_state global_sl_lock global_sl_unlock : loc): function := {
    f_args := [
      ("size", it_layout size_t),
      ("ptr", void*)
    ],
    f_local_vars := [
      ("entry", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_175 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_175 ((LocInfoE loc_176 (use{IntOp size_t} (LocInfoE loc_177 ("size")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_178 (i2v (layout_of struct_alloc_entry).ly_size size_t)))
        then
        locinfo: loc_172 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#1" :=
        "entry" <-{ PtrOp }
          LocInfoE loc_167 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_167 (use{PtrOp} (LocInfoE loc_168 ("ptr"))))) ;
        locinfo: loc_132 ;
        LocInfoE loc_162 ((LocInfoE loc_163 (!{PtrOp} (LocInfoE loc_164 ("entry")))) at{struct_alloc_entry} "size") <-{ IntOp size_t }
          LocInfoE loc_165 (use{IntOp size_t} (LocInfoE loc_166 ("size"))) ;
        locinfo: loc_133 ;
        expr: (LocInfoE loc_133 (Call (LocInfoE loc_158 (global_sl_lock)) [ LocInfoE loc_159 (&(LocInfoE loc_160 ((LocInfoE loc_161 (global_allocator_state)) at{struct_alloc_state} "lock"))) ])) ;
        locinfo: loc_134 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_154 (&(LocInfoE loc_155 ((LocInfoE loc_156 (global_allocator_state)) at{struct_alloc_state} "data")))) ;
        locinfo: loc_136 ;
        LocInfoE loc_148 ((LocInfoE loc_149 (!{PtrOp} (LocInfoE loc_150 ("entry")))) at{struct_alloc_entry} "next") <-{ PtrOp }
          LocInfoE loc_151 (use{PtrOp} (LocInfoE loc_152 ((LocInfoE loc_153 (global_allocator_state)) at{struct_alloc_state} "data"))) ;
        locinfo: loc_137 ;
        LocInfoE loc_144 ((LocInfoE loc_145 (global_allocator_state)) at{struct_alloc_state} "data") <-{ PtrOp }
          LocInfoE loc_146 (use{PtrOp} (LocInfoE loc_147 ("entry"))) ;
        locinfo: loc_138 ;
        expr: (LocInfoE loc_138 (Call (LocInfoE loc_140 (global_sl_unlock)) [ LocInfoE loc_141 (&(LocInfoE loc_142 ((LocInfoE loc_143 (global_allocator_state)) at{struct_alloc_state} "lock"))) ])) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_172 ;
        Return (VOID)
      ]> (
      <[ "#3" :=
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [talloc_array]. -/
  def impl_talloc_array (global_talloc : loc): function := {
    f_args := [
      ("size", it_layout size_t),
      ("n", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_181 ;
        Return (LocInfoE loc_182 (Call (LocInfoE loc_184 (global_talloc)) [ LocInfoE loc_185 ((LocInfoE loc_186 (use{IntOp size_t} (LocInfoE loc_187 ("n")))) ×{IntOp size_t, IntOp size_t} (LocInfoE loc_188 (use{IntOp size_t} (LocInfoE loc_189 ("size"))))) ]))
      ]> ∅
    )
  }

  /- Definition of function [tfree_array]. -/
  def impl_tfree_array (global_tfree : loc): function := {
    f_args := [
      ("size", it_layout size_t),
      ("n", it_layout size_t),
      ("ptr", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_192 ;
        expr: (LocInfoE loc_192 (Call (LocInfoE loc_194 (global_tfree)) [ LocInfoE loc_195 ((LocInfoE loc_196 (use{IntOp size_t} (LocInfoE loc_197 ("n")))) ×{IntOp size_t, IntOp size_t} (LocInfoE loc_198 (use{IntOp size_t} (LocInfoE loc_199 ("size"))))) ,
        LocInfoE loc_200 (use{PtrOp} (LocInfoE loc_201 ("ptr"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [init_talloc]. -/
  def impl_init_talloc (global_allocator_state global_sl_init : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_204 ;
        expr: (LocInfoE loc_204 (Call (LocInfoE loc_210 (global_sl_init)) [ LocInfoE loc_211 (&(LocInfoE loc_212 ((LocInfoE loc_213 (global_allocator_state)) at{struct_alloc_state} "lock"))) ])) ;
        locinfo: loc_205 ;
        LocInfoE loc_206 ((LocInfoE loc_207 (global_allocator_state)) at{struct_alloc_state} "data") <-{ PtrOp }
          LocInfoE loc_208 (NULL) ;
        Return (VOID)
      ]> ∅
    )
  }
end code
end RefinedCExamples.tutorial.t04_alloc.generated_code
