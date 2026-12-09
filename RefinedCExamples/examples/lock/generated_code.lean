import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.lock.generated_code
/- Generated from [examples/lock.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/lock.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 40 4 40 19
  def loc_12 : location_info := LocationInfo file_1 41 4 41 22
  def loc_13 : location_info := LocationInfo file_1 42 4 42 27
  def loc_14 : location_info := LocationInfo file_1 43 4 43 28
  def loc_15 : location_info := LocationInfo file_1 44 4 44 22
  def loc_16 : location_info := LocationInfo file_1 44 4 44 11
  def loc_17 : location_info := LocationInfo file_1 44 4 44 11
  def loc_18 : location_info := LocationInfo file_1 44 12 44 20
  def loc_19 : location_info := LocationInfo file_1 44 13 44 20
  def loc_20 : location_info := LocationInfo file_1 44 13 44 14
  def loc_21 : location_info := LocationInfo file_1 44 13 44 14
  def loc_22 : location_info := LocationInfo file_1 43 4 43 22
  def loc_23 : location_info := LocationInfo file_1 43 4 43 20
  def loc_24 : location_info := LocationInfo file_1 43 4 43 5
  def loc_25 : location_info := LocationInfo file_1 43 4 43 5
  def loc_26 : location_info := LocationInfo file_1 43 25 43 27
  def loc_27 : location_info := LocationInfo file_1 42 4 42 22
  def loc_28 : location_info := LocationInfo file_1 42 4 42 20
  def loc_29 : location_info := LocationInfo file_1 42 4 42 5
  def loc_30 : location_info := LocationInfo file_1 42 4 42 5
  def loc_31 : location_info := LocationInfo file_1 42 25 42 26
  def loc_32 : location_info := LocationInfo file_1 41 4 41 17
  def loc_33 : location_info := LocationInfo file_1 41 4 41 5
  def loc_34 : location_info := LocationInfo file_1 41 4 41 5
  def loc_35 : location_info := LocationInfo file_1 41 20 41 21
  def loc_36 : location_info := LocationInfo file_1 40 4 40 14
  def loc_37 : location_info := LocationInfo file_1 40 4 40 5
  def loc_38 : location_info := LocationInfo file_1 40 4 40 5
  def loc_39 : location_info := LocationInfo file_1 40 17 40 18
  def loc_42 : location_info := LocationInfo file_1 51 4 51 19
  def loc_43 : location_info := LocationInfo file_1 51 4 51 14
  def loc_44 : location_info := LocationInfo file_1 51 4 51 5
  def loc_45 : location_info := LocationInfo file_1 51 4 51 5
  def loc_46 : location_info := LocationInfo file_1 51 17 51 18
  def loc_47 : location_info := LocationInfo file_1 51 17 51 18
  def loc_50 : location_info := LocationInfo file_1 59 4 59 22
  def loc_51 : location_info := LocationInfo file_1 59 11 59 21
  def loc_52 : location_info := LocationInfo file_1 59 11 59 21
  def loc_53 : location_info := LocationInfo file_1 59 11 59 12
  def loc_54 : location_info := LocationInfo file_1 59 11 59 12
  def loc_57 : location_info := LocationInfo file_1 66 4 66 22
  def loc_58 : location_info := LocationInfo file_1 68 4 68 46
  def loc_59 : location_info := LocationInfo file_1 68 46 68 29
  def loc_60 : location_info := LocationInfo file_1 70 4 70 22
  def loc_61 : location_info := LocationInfo file_1 71 4 71 24
  def loc_62 : location_info := LocationInfo file_1 71 4 71 13
  def loc_63 : location_info := LocationInfo file_1 71 4 71 13
  def loc_64 : location_info := LocationInfo file_1 71 14 71 22
  def loc_65 : location_info := LocationInfo file_1 71 15 71 22
  def loc_66 : location_info := LocationInfo file_1 71 15 71 16
  def loc_67 : location_info := LocationInfo file_1 71 15 71 16
  def loc_68 : location_info := LocationInfo file_1 70 4 70 17
  def loc_69 : location_info := LocationInfo file_1 70 4 70 5
  def loc_70 : location_info := LocationInfo file_1 70 4 70 5
  def loc_71 : location_info := LocationInfo file_1 70 20 70 21
  def loc_72 : location_info := LocationInfo file_1 70 20 70 21
  def loc_73 : location_info := LocationInfo file_1 68 29 68 45
  def loc_74 : location_info := LocationInfo file_1 68 30 68 45
  def loc_75 : location_info := LocationInfo file_1 68 31 68 32
  def loc_76 : location_info := LocationInfo file_1 68 31 68 32
  def loc_77 : location_info := LocationInfo file_1 66 4 66 11
  def loc_78 : location_info := LocationInfo file_1 66 4 66 11
  def loc_79 : location_info := LocationInfo file_1 66 12 66 20
  def loc_80 : location_info := LocationInfo file_1 66 13 66 20
  def loc_81 : location_info := LocationInfo file_1 66 13 66 14
  def loc_82 : location_info := LocationInfo file_1 66 13 66 14
  def loc_85 : location_info := LocationInfo file_1 80 4 80 22
  def loc_86 : location_info := LocationInfo file_1 81 4 81 46
  def loc_87 : location_info := LocationInfo file_1 81 46 81 29
  def loc_88 : location_info := LocationInfo file_1 83 4 83 31
  def loc_89 : location_info := LocationInfo file_1 85 4 85 24
  def loc_90 : location_info := LocationInfo file_1 86 4 86 15
  def loc_91 : location_info := LocationInfo file_1 86 11 86 14
  def loc_92 : location_info := LocationInfo file_1 86 11 86 14
  def loc_93 : location_info := LocationInfo file_1 85 4 85 13
  def loc_94 : location_info := LocationInfo file_1 85 4 85 13
  def loc_95 : location_info := LocationInfo file_1 85 14 85 22
  def loc_96 : location_info := LocationInfo file_1 85 15 85 22
  def loc_97 : location_info := LocationInfo file_1 85 15 85 16
  def loc_98 : location_info := LocationInfo file_1 85 15 85 16
  def loc_99 : location_info := LocationInfo file_1 83 17 83 30
  def loc_100 : location_info := LocationInfo file_1 83 17 83 30
  def loc_101 : location_info := LocationInfo file_1 83 17 83 18
  def loc_102 : location_info := LocationInfo file_1 83 17 83 18
  def loc_105 : location_info := LocationInfo file_1 81 29 81 45
  def loc_106 : location_info := LocationInfo file_1 81 30 81 45
  def loc_107 : location_info := LocationInfo file_1 81 31 81 32
  def loc_108 : location_info := LocationInfo file_1 81 31 81 32
  def loc_109 : location_info := LocationInfo file_1 80 4 80 11
  def loc_110 : location_info := LocationInfo file_1 80 4 80 11
  def loc_111 : location_info := LocationInfo file_1 80 12 80 20
  def loc_112 : location_info := LocationInfo file_1 80 13 80 20
  def loc_113 : location_info := LocationInfo file_1 80 13 80 14
  def loc_114 : location_info := LocationInfo file_1 80 13 80 14
  def loc_117 : location_info := LocationInfo file_1 95 4 95 22
  def loc_118 : location_info := LocationInfo file_1 96 4 96 49
  def loc_119 : location_info := LocationInfo file_1 96 49 96 32
  def loc_120 : location_info := LocationInfo file_1 98 4 101 5
  def loc_121 : location_info := LocationInfo file_1 102 4 102 36
  def loc_122 : location_info := LocationInfo file_1 104 4 104 24
  def loc_123 : location_info := LocationInfo file_1 105 4 105 15
  def loc_124 : location_info := LocationInfo file_1 105 11 105 14
  def loc_125 : location_info := LocationInfo file_1 105 11 105 14
  def loc_126 : location_info := LocationInfo file_1 104 4 104 13
  def loc_127 : location_info := LocationInfo file_1 104 4 104 13
  def loc_128 : location_info := LocationInfo file_1 104 14 104 22
  def loc_129 : location_info := LocationInfo file_1 104 15 104 22
  def loc_130 : location_info := LocationInfo file_1 104 15 104 16
  def loc_131 : location_info := LocationInfo file_1 104 15 104 16
  def loc_132 : location_info := LocationInfo file_1 102 17 102 35
  def loc_133 : location_info := LocationInfo file_1 102 17 102 35
  def loc_134 : location_info := LocationInfo file_1 102 17 102 33
  def loc_135 : location_info := LocationInfo file_1 102 17 102 18
  def loc_136 : location_info := LocationInfo file_1 102 17 102 18
  def loc_139 : location_info := LocationInfo file_1 98 40 101 5
  def loc_140 : location_info := LocationInfo file_1 99 8 99 32
  def loc_141 : location_info := LocationInfo file_1 100 8 100 32
  def loc_142 : location_info := LocationInfo file_1 100 8 100 26
  def loc_143 : location_info := LocationInfo file_1 100 8 100 24
  def loc_144 : location_info := LocationInfo file_1 100 8 100 9
  def loc_145 : location_info := LocationInfo file_1 100 8 100 9
  def loc_146 : location_info := LocationInfo file_1 100 8 100 32
  def loc_147 : location_info := LocationInfo file_1 100 8 100 32
  def loc_148 : location_info := LocationInfo file_1 100 8 100 26
  def loc_149 : location_info := LocationInfo file_1 100 8 100 24
  def loc_150 : location_info := LocationInfo file_1 100 8 100 9
  def loc_151 : location_info := LocationInfo file_1 100 8 100 9
  def loc_152 : location_info := LocationInfo file_1 100 30 100 31
  def loc_153 : location_info := LocationInfo file_1 99 8 99 26
  def loc_154 : location_info := LocationInfo file_1 99 8 99 24
  def loc_155 : location_info := LocationInfo file_1 99 8 99 9
  def loc_156 : location_info := LocationInfo file_1 99 8 99 9
  def loc_157 : location_info := LocationInfo file_1 99 8 99 32
  def loc_158 : location_info := LocationInfo file_1 99 8 99 32
  def loc_159 : location_info := LocationInfo file_1 99 8 99 26
  def loc_160 : location_info := LocationInfo file_1 99 8 99 24
  def loc_161 : location_info := LocationInfo file_1 99 8 99 9
  def loc_162 : location_info := LocationInfo file_1 99 8 99 9
  def loc_163 : location_info := LocationInfo file_1 99 30 99 31
  def loc_164 : location_info := LocationInfo file_1 98 4 101 5
  def loc_165 : location_info := LocationInfo file_1 98 8 98 38
  def loc_166 : location_info := LocationInfo file_1 98 8 98 26
  def loc_167 : location_info := LocationInfo file_1 98 8 98 26
  def loc_168 : location_info := LocationInfo file_1 98 8 98 24
  def loc_169 : location_info := LocationInfo file_1 98 8 98 9
  def loc_170 : location_info := LocationInfo file_1 98 8 98 9
  def loc_171 : location_info := LocationInfo file_1 98 29 98 38
  def loc_172 : location_info := LocationInfo file_1 98 37 98 38
  def loc_173 : location_info := LocationInfo file_1 96 29 96 48
  def loc_174 : location_info := LocationInfo file_1 96 30 96 48
  def loc_175 : location_info := LocationInfo file_1 96 31 96 32
  def loc_176 : location_info := LocationInfo file_1 96 31 96 32
  def loc_177 : location_info := LocationInfo file_1 95 4 95 11
  def loc_178 : location_info := LocationInfo file_1 95 4 95 11
  def loc_179 : location_info := LocationInfo file_1 95 12 95 20
  def loc_180 : location_info := LocationInfo file_1 95 13 95 20
  def loc_181 : location_info := LocationInfo file_1 95 13 95 14
  def loc_182 : location_info := LocationInfo file_1 95 13 95 14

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

  /- Definition of struct [lock_test_inner]. -/
  def struct_lock_test_inner : struct_layout := {
    sl_members := [
      (some "a", it_layout size_t),
      (some "b", it_layout size_t)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [lock_test]. -/
  def struct_lock_test : struct_layout := {
    sl_members := [
      (some "outside", it_layout size_t),
      (some "lock", layout_of struct_spinlock),
      (none, Layout 7 0),
      (some "locked_int", it_layout size_t),
      (some "locked_struct", layout_of struct_lock_test_inner)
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

  /- Definition of function [init]. -/
  def impl_init (global_sl_init : loc): function := {
    f_args := [
      ("t", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        LocInfoE loc_36 ((LocInfoE loc_37 (!{PtrOp} (LocInfoE loc_38 ("t")))) at{struct_lock_test} "outside") <-{ IntOp size_t }
          LocInfoE loc_39 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_39 (i2v 0 i32))) ;
        locinfo: loc_12 ;
        LocInfoE loc_32 ((LocInfoE loc_33 (!{PtrOp} (LocInfoE loc_34 ("t")))) at{struct_lock_test} "locked_int") <-{ IntOp size_t }
          LocInfoE loc_35 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_35 (i2v 0 i32))) ;
        locinfo: loc_13 ;
        LocInfoE loc_27 ((LocInfoE loc_28 ((LocInfoE loc_29 (!{PtrOp} (LocInfoE loc_30 ("t")))) at{struct_lock_test} "locked_struct")) at{struct_lock_test_inner} "a") <-{ IntOp size_t }
          LocInfoE loc_31 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_31 (i2v 0 i32))) ;
        locinfo: loc_14 ;
        LocInfoE loc_22 ((LocInfoE loc_23 ((LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ("t")))) at{struct_lock_test} "locked_struct")) at{struct_lock_test_inner} "b") <-{ IntOp size_t }
          LocInfoE loc_26 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_26 (i2v 10 i32))) ;
        locinfo: loc_15 ;
        expr: (LocInfoE loc_15 (Call (LocInfoE loc_17 (global_sl_init)) [ LocInfoE loc_18 (&(LocInfoE loc_19 ((LocInfoE loc_20 (!{PtrOp} (LocInfoE loc_21 ("t")))) at{struct_lock_test} "lock"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [write_outside]. -/
  def impl_write_outside : function := {
    f_args := [
      ("t", void*),
      ("n", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_42 ;
        LocInfoE loc_43 ((LocInfoE loc_44 (!{PtrOp} (LocInfoE loc_45 ("t")))) at{struct_lock_test} "outside") <-{ IntOp size_t }
          LocInfoE loc_46 (use{IntOp size_t} (LocInfoE loc_47 ("n"))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [read_outside]. -/
  def impl_read_outside : function := {
    f_args := [
      ("t", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_50 ;
        Return (LocInfoE loc_51 (use{IntOp size_t} (LocInfoE loc_52 ((LocInfoE loc_53 (!{PtrOp} (LocInfoE loc_54 ("t")))) at{struct_lock_test} "outside"))))
      ]> ∅
    )
  }

  /- Definition of function [write_locked]. -/
  def impl_write_locked (global_sl_lock global_sl_unlock : loc): function := {
    f_args := [
      ("t", void*),
      ("n", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_57 ;
        expr: (LocInfoE loc_57 (Call (LocInfoE loc_78 (global_sl_lock)) [ LocInfoE loc_79 (&(LocInfoE loc_80 ((LocInfoE loc_81 (!{PtrOp} (LocInfoE loc_82 ("t")))) at{struct_lock_test} "lock"))) ])) ;
        locinfo: loc_58 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_73 (&(LocInfoE loc_74 ((LocInfoE loc_75 (!{PtrOp} (LocInfoE loc_76 ("t")))) at{struct_lock_test} "locked_int")))) ;
        locinfo: loc_60 ;
        LocInfoE loc_68 ((LocInfoE loc_69 (!{PtrOp} (LocInfoE loc_70 ("t")))) at{struct_lock_test} "locked_int") <-{ IntOp size_t }
          LocInfoE loc_71 (use{IntOp size_t} (LocInfoE loc_72 ("n"))) ;
        locinfo: loc_61 ;
        expr: (LocInfoE loc_61 (Call (LocInfoE loc_63 (global_sl_unlock)) [ LocInfoE loc_64 (&(LocInfoE loc_65 ((LocInfoE loc_66 (!{PtrOp} (LocInfoE loc_67 ("t")))) at{struct_lock_test} "lock"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [read_locked]. -/
  def impl_read_locked (global_sl_lock global_sl_unlock : loc): function := {
    f_args := [
      ("t", void*)
    ],
    f_local_vars := [
      ("ret", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_85 ;
        expr: (LocInfoE loc_85 (Call (LocInfoE loc_110 (global_sl_lock)) [ LocInfoE loc_111 (&(LocInfoE loc_112 ((LocInfoE loc_113 (!{PtrOp} (LocInfoE loc_114 ("t")))) at{struct_lock_test} "lock"))) ])) ;
        locinfo: loc_86 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_105 (&(LocInfoE loc_106 ((LocInfoE loc_107 (!{PtrOp} (LocInfoE loc_108 ("t")))) at{struct_lock_test} "locked_int")))) ;
        "ret" <-{ IntOp size_t }
          LocInfoE loc_99 (use{IntOp size_t} (LocInfoE loc_100 ((LocInfoE loc_101 (!{PtrOp} (LocInfoE loc_102 ("t")))) at{struct_lock_test} "locked_int"))) ;
        locinfo: loc_89 ;
        expr: (LocInfoE loc_89 (Call (LocInfoE loc_94 (global_sl_unlock)) [ LocInfoE loc_95 (&(LocInfoE loc_96 ((LocInfoE loc_97 (!{PtrOp} (LocInfoE loc_98 ("t")))) at{struct_lock_test} "lock"))) ])) ;
        locinfo: loc_90 ;
        Return (LocInfoE loc_91 (use{IntOp size_t} (LocInfoE loc_92 ("ret"))))
      ]> ∅
    )
  }

  /- Definition of function [increment]. -/
  def impl_increment (global_sl_lock global_sl_unlock : loc): function := {
    f_args := [
      ("t", void*)
    ],
    f_local_vars := [
      ("ret", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_117 ;
        expr: (LocInfoE loc_117 (Call (LocInfoE loc_178 (global_sl_lock)) [ LocInfoE loc_179 (&(LocInfoE loc_180 ((LocInfoE loc_181 (!{PtrOp} (LocInfoE loc_182 ("t")))) at{struct_lock_test} "lock"))) ])) ;
        locinfo: loc_118 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_173 (&(LocInfoE loc_174 ((LocInfoE loc_175 (!{PtrOp} (LocInfoE loc_176 ("t")))) at{struct_lock_test} "locked_struct")))) ;
        locinfo: loc_165 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_165 ((LocInfoE loc_166 (use{IntOp size_t} (LocInfoE loc_167 ((LocInfoE loc_168 ((LocInfoE loc_169 (!{PtrOp} (LocInfoE loc_170 ("t")))) at{struct_lock_test} "locked_struct")) at{struct_lock_test_inner} "b")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_171 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_172 (i2v 0 i32)))))
        then
        locinfo: loc_140 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#1" :=
        "ret" <-{ IntOp size_t }
          LocInfoE loc_132 (use{IntOp size_t} (LocInfoE loc_133 ((LocInfoE loc_134 ((LocInfoE loc_135 (!{PtrOp} (LocInfoE loc_136 ("t")))) at{struct_lock_test} "locked_struct")) at{struct_lock_test_inner} "a"))) ;
        locinfo: loc_122 ;
        expr: (LocInfoE loc_122 (Call (LocInfoE loc_127 (global_sl_unlock)) [ LocInfoE loc_128 (&(LocInfoE loc_129 ((LocInfoE loc_130 (!{PtrOp} (LocInfoE loc_131 ("t")))) at{struct_lock_test} "lock"))) ])) ;
        locinfo: loc_123 ;
        Return (LocInfoE loc_124 (use{IntOp size_t} (LocInfoE loc_125 ("ret"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_140 ;
        LocInfoE loc_153 ((LocInfoE loc_154 ((LocInfoE loc_155 (!{PtrOp} (LocInfoE loc_156 ("t")))) at{struct_lock_test} "locked_struct")) at{struct_lock_test_inner} "a") <-{ IntOp size_t }
          LocInfoE loc_157 ((LocInfoE loc_158 (use{IntOp size_t} (LocInfoE loc_159 ((LocInfoE loc_160 ((LocInfoE loc_161 (!{PtrOp} (LocInfoE loc_162 ("t")))) at{struct_lock_test} "locked_struct")) at{struct_lock_test_inner} "a")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_163 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_163 (i2v 1 i32))))) ;
        locinfo: loc_141 ;
        LocInfoE loc_142 ((LocInfoE loc_143 ((LocInfoE loc_144 (!{PtrOp} (LocInfoE loc_145 ("t")))) at{struct_lock_test} "locked_struct")) at{struct_lock_test_inner} "b") <-{ IntOp size_t }
          LocInfoE loc_146 ((LocInfoE loc_147 (use{IntOp size_t} (LocInfoE loc_148 ((LocInfoE loc_149 ((LocInfoE loc_150 (!{PtrOp} (LocInfoE loc_151 ("t")))) at{struct_lock_test} "locked_struct")) at{struct_lock_test_inner} "b")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_152 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_152 (i2v 1 i32))))) ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        Goto "#1"
      ]> ∅)))
    )
  }
end code
end RefinedCExamples.examples.lock.generated_code
