import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.paper_example_2_1.generated_code
/- Generated from [examples/paper_example_2_1.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/paper_example_2_1.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 33 2 33 40
  def loc_12 : location_info := LocationInfo file_1 34 2 34 15
  def loc_13 : location_info := LocationInfo file_1 35 2 35 28
  def loc_14 : location_info := LocationInfo file_1 35 9 35 27
  def loc_15 : location_info := LocationInfo file_1 35 9 35 18
  def loc_16 : location_info := LocationInfo file_1 35 9 35 18
  def loc_17 : location_info := LocationInfo file_1 35 9 35 10
  def loc_18 : location_info := LocationInfo file_1 35 9 35 10
  def loc_19 : location_info := LocationInfo file_1 35 21 35 27
  def loc_20 : location_info := LocationInfo file_1 35 21 35 27
  def loc_21 : location_info := LocationInfo file_1 35 21 35 22
  def loc_22 : location_info := LocationInfo file_1 35 21 35 22
  def loc_23 : location_info := LocationInfo file_1 34 2 34 8
  def loc_24 : location_info := LocationInfo file_1 34 2 34 3
  def loc_25 : location_info := LocationInfo file_1 34 2 34 3
  def loc_26 : location_info := LocationInfo file_1 34 2 34 15
  def loc_27 : location_info := LocationInfo file_1 34 2 34 15
  def loc_28 : location_info := LocationInfo file_1 34 2 34 8
  def loc_29 : location_info := LocationInfo file_1 34 2 34 3
  def loc_30 : location_info := LocationInfo file_1 34 2 34 3
  def loc_31 : location_info := LocationInfo file_1 34 12 34 14
  def loc_32 : location_info := LocationInfo file_1 34 12 34 14
  def loc_33 : location_info := LocationInfo file_1 33 18 33 40
  def loc_34 : location_info := LocationInfo file_1 33 25 33 39
  def loc_35 : location_info := LocationInfo file_1 33 2 33 40
  def loc_36 : location_info := LocationInfo file_1 33 5 33 16
  def loc_37 : location_info := LocationInfo file_1 33 5 33 7
  def loc_38 : location_info := LocationInfo file_1 33 5 33 7
  def loc_39 : location_info := LocationInfo file_1 33 10 33 16
  def loc_40 : location_info := LocationInfo file_1 33 10 33 16
  def loc_41 : location_info := LocationInfo file_1 33 10 33 11
  def loc_42 : location_info := LocationInfo file_1 33 10 33 11
  def loc_45 : location_info := LocationInfo file_1 45 2 45 40
  def loc_46 : location_info := LocationInfo file_1 46 2 46 15
  def loc_47 : location_info := LocationInfo file_1 47 2 47 33
  def loc_48 : location_info := LocationInfo file_1 48 2 48 18
  def loc_49 : location_info := LocationInfo file_1 49 2 49 13
  def loc_50 : location_info := LocationInfo file_1 49 9 49 12
  def loc_51 : location_info := LocationInfo file_1 49 9 49 12
  def loc_52 : location_info := LocationInfo file_1 48 2 48 11
  def loc_53 : location_info := LocationInfo file_1 48 2 48 3
  def loc_54 : location_info := LocationInfo file_1 48 2 48 3
  def loc_55 : location_info := LocationInfo file_1 48 2 48 18
  def loc_56 : location_info := LocationInfo file_1 48 2 48 18
  def loc_57 : location_info := LocationInfo file_1 48 2 48 11
  def loc_58 : location_info := LocationInfo file_1 48 2 48 3
  def loc_59 : location_info := LocationInfo file_1 48 2 48 3
  def loc_60 : location_info := LocationInfo file_1 48 15 48 17
  def loc_61 : location_info := LocationInfo file_1 48 15 48 17
  def loc_62 : location_info := LocationInfo file_1 47 23 47 32
  def loc_63 : location_info := LocationInfo file_1 47 23 47 32
  def loc_64 : location_info := LocationInfo file_1 47 23 47 24
  def loc_65 : location_info := LocationInfo file_1 47 23 47 24
  def loc_68 : location_info := LocationInfo file_1 46 2 46 8
  def loc_69 : location_info := LocationInfo file_1 46 2 46 3
  def loc_70 : location_info := LocationInfo file_1 46 2 46 3
  def loc_71 : location_info := LocationInfo file_1 46 2 46 15
  def loc_72 : location_info := LocationInfo file_1 46 2 46 15
  def loc_73 : location_info := LocationInfo file_1 46 2 46 8
  def loc_74 : location_info := LocationInfo file_1 46 2 46 3
  def loc_75 : location_info := LocationInfo file_1 46 2 46 3
  def loc_76 : location_info := LocationInfo file_1 46 12 46 14
  def loc_77 : location_info := LocationInfo file_1 46 12 46 14
  def loc_78 : location_info := LocationInfo file_1 45 18 45 40
  def loc_79 : location_info := LocationInfo file_1 45 25 45 39
  def loc_80 : location_info := LocationInfo file_1 45 2 45 40
  def loc_81 : location_info := LocationInfo file_1 45 5 45 16
  def loc_82 : location_info := LocationInfo file_1 45 5 45 7
  def loc_83 : location_info := LocationInfo file_1 45 5 45 7
  def loc_84 : location_info := LocationInfo file_1 45 10 45 16
  def loc_85 : location_info := LocationInfo file_1 45 10 45 16
  def loc_86 : location_info := LocationInfo file_1 45 10 45 11
  def loc_87 : location_info := LocationInfo file_1 45 10 45 11
  def loc_90 : location_info := LocationInfo file_1 67 2 67 17
  def loc_91 : location_info := LocationInfo file_1 68 2 68 35
  def loc_92 : location_info := LocationInfo file_1 68 35 68 18
  def loc_93 : location_info := LocationInfo file_1 69 2 69 33
  def loc_94 : location_info := LocationInfo file_1 70 2 70 19
  def loc_95 : location_info := LocationInfo file_1 71 2 71 13
  def loc_96 : location_info := LocationInfo file_1 71 9 71 12
  def loc_97 : location_info := LocationInfo file_1 71 9 71 12
  def loc_98 : location_info := LocationInfo file_1 70 2 70 11
  def loc_99 : location_info := LocationInfo file_1 70 2 70 11
  def loc_100 : location_info := LocationInfo file_1 70 12 70 17
  def loc_101 : location_info := LocationInfo file_1 70 13 70 17
  def loc_102 : location_info := LocationInfo file_1 69 14 69 32
  def loc_103 : location_info := LocationInfo file_1 69 14 69 19
  def loc_104 : location_info := LocationInfo file_1 69 14 69 19
  def loc_105 : location_info := LocationInfo file_1 69 20 69 25
  def loc_106 : location_info := LocationInfo file_1 69 21 69 25
  def loc_107 : location_info := LocationInfo file_1 69 27 69 31
  def loc_108 : location_info := LocationInfo file_1 69 27 69 31
  def loc_111 : location_info := LocationInfo file_1 68 27 68 34
  def loc_112 : location_info := LocationInfo file_1 68 28 68 34
  def loc_113 : location_info := LocationInfo file_1 67 2 67 9
  def loc_114 : location_info := LocationInfo file_1 67 2 67 9
  def loc_115 : location_info := LocationInfo file_1 67 10 67 15
  def loc_116 : location_info := LocationInfo file_1 67 11 67 15
  def loc_119 : location_info := LocationInfo file_1 85 2 85 10
  def loc_120 : location_info := LocationInfo file_1 85 2 85 4
  def loc_121 : location_info := LocationInfo file_1 85 2 85 4
  def loc_122 : location_info := LocationInfo file_1 85 2 85 4
  def loc_123 : location_info := LocationInfo file_1 85 5 85 8
  def loc_124 : location_info := LocationInfo file_1 85 5 85 8
  def loc_127 : location_info := LocationInfo file_1 91 2 91 24
  def loc_128 : location_info := LocationInfo file_1 92 2 92 30
  def loc_129 : location_info := LocationInfo file_1 92 2 92 19
  def loc_130 : location_info := LocationInfo file_1 92 2 92 19
  def loc_131 : location_info := LocationInfo file_1 92 20 92 28
  def loc_132 : location_info := LocationInfo file_1 92 20 92 28
  def loc_133 : location_info := LocationInfo file_1 92 21 92 28
  def loc_134 : location_info := LocationInfo file_1 92 21 92 28
  def loc_135 : location_info := LocationInfo file_1 91 20 91 23
  def loc_136 : location_info := LocationInfo file_1 91 20 91 23
  def loc_141 : location_info := LocationInfo file_1 101 2 101 12
  def loc_142 : location_info := LocationInfo file_1 102 2 102 47
  def loc_143 : location_info := LocationInfo file_1 103 2 103 23
  def loc_144 : location_info := LocationInfo file_1 103 2 103 19
  def loc_145 : location_info := LocationInfo file_1 103 2 103 19
  def loc_146 : location_info := LocationInfo file_1 103 20 103 21
  def loc_147 : location_info := LocationInfo file_1 102 2 102 6
  def loc_148 : location_info := LocationInfo file_1 102 2 102 6
  def loc_149 : location_info := LocationInfo file_1 102 7 102 37
  def loc_150 : location_info := LocationInfo file_1 102 39 102 45
  def loc_151 : location_info := LocationInfo file_1 102 40 102 45
  def loc_152 : location_info := LocationInfo file_1 101 2 101 7
  def loc_153 : location_info := LocationInfo file_1 101 10 101 11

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

  /- Definition of struct [mem_t]. -/
  def struct_mem_t : struct_layout := {
    sl_members := [
      (some "len", it_layout size_t),
      (some "buffer", void*)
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

  /- Definition of function [alloc]. -/
  def impl_alloc : function := {
    f_args := [
      ("d", void*),
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_36 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_36 ((LocInfoE loc_37 (use{IntOp size_t} (LocInfoE loc_38 ("sz")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_39 (use{IntOp size_t} (LocInfoE loc_40 ((LocInfoE loc_41 (!{PtrOp} (LocInfoE loc_42 ("d")))) at{struct_mem_t} "len")))))
        then
        locinfo: loc_33 ;
          Goto "#2"
        else
        locinfo: loc_12 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_12 ;
        LocInfoE loc_23 ((LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ("d")))) at{struct_mem_t} "len") <-{ IntOp size_t }
          LocInfoE loc_26 ((LocInfoE loc_27 (use{IntOp size_t} (LocInfoE loc_28 ((LocInfoE loc_29 (!{PtrOp} (LocInfoE loc_30 ("d")))) at{struct_mem_t} "len")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_31 (use{IntOp size_t} (LocInfoE loc_32 ("sz"))))) ;
        locinfo: loc_13 ;
        Return (LocInfoE loc_14 ((LocInfoE loc_15 (use{PtrOp} (LocInfoE loc_16 ((LocInfoE loc_17 (!{PtrOp} (LocInfoE loc_18 ("d")))) at{struct_mem_t} "buffer")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_19 (use{IntOp size_t} (LocInfoE loc_20 ((LocInfoE loc_21 (!{PtrOp} (LocInfoE loc_22 ("d")))) at{struct_mem_t} "len"))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_33 ;
        Return (LocInfoE loc_34 (NULL))
      ]> (
      <[ "#3" :=
        locinfo: loc_12 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [alloc_from_start]. -/
  def impl_alloc_from_start : function := {
    f_args := [
      ("d", void*),
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
      ("res", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_81 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_81 ((LocInfoE loc_82 (use{IntOp size_t} (LocInfoE loc_83 ("sz")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_84 (use{IntOp size_t} (LocInfoE loc_85 ((LocInfoE loc_86 (!{PtrOp} (LocInfoE loc_87 ("d")))) at{struct_mem_t} "len")))))
        then
        locinfo: loc_78 ;
          Goto "#2"
        else
        locinfo: loc_46 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_46 ;
        LocInfoE loc_68 ((LocInfoE loc_69 (!{PtrOp} (LocInfoE loc_70 ("d")))) at{struct_mem_t} "len") <-{ IntOp size_t }
          LocInfoE loc_71 ((LocInfoE loc_72 (use{IntOp size_t} (LocInfoE loc_73 ((LocInfoE loc_74 (!{PtrOp} (LocInfoE loc_75 ("d")))) at{struct_mem_t} "len")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_76 (use{IntOp size_t} (LocInfoE loc_77 ("sz"))))) ;
        "res" <-{ PtrOp }
          LocInfoE loc_62 (use{PtrOp} (LocInfoE loc_63 ((LocInfoE loc_64 (!{PtrOp} (LocInfoE loc_65 ("d")))) at{struct_mem_t} "buffer"))) ;
        locinfo: loc_48 ;
        LocInfoE loc_52 ((LocInfoE loc_53 (!{PtrOp} (LocInfoE loc_54 ("d")))) at{struct_mem_t} "buffer") <-{ PtrOp }
          LocInfoE loc_55 ((LocInfoE loc_56 (use{PtrOp} (LocInfoE loc_57 ((LocInfoE loc_58 (!{PtrOp} (LocInfoE loc_59 ("d")))) at{struct_mem_t} "buffer")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_60 (use{IntOp size_t} (LocInfoE loc_61 ("sz"))))) ;
        locinfo: loc_49 ;
        Return (LocInfoE loc_50 (use{PtrOp} (LocInfoE loc_51 ("res"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_78 ;
        Return (LocInfoE loc_79 (NULL))
      ]> (
      <[ "#3" :=
        locinfo: loc_46 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [thread_safe_alloc]. -/
  def impl_thread_safe_alloc (global_data global_lock global_alloc global_sl_lock global_sl_unlock : loc): function := {
    f_args := [
      ("size", it_layout size_t)
    ],
    f_local_vars := [
      ("ret", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_90 ;
        expr: (LocInfoE loc_90 (Call (LocInfoE loc_114 (global_sl_lock)) [ LocInfoE loc_115 (&(LocInfoE loc_116 (global_lock))) ])) ;
        locinfo: loc_91 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_111 (&(LocInfoE loc_112 (global_data)))) ;
        "ret" <-{ PtrOp }
          LocInfoE loc_102 (Call (LocInfoE loc_104 (global_alloc)) [ LocInfoE loc_105 (&(LocInfoE loc_106 (global_data))) ,
          LocInfoE loc_107 (use{IntOp size_t} (LocInfoE loc_108 ("size"))) ]) ;
        locinfo: loc_94 ;
        expr: (LocInfoE loc_94 (Call (LocInfoE loc_99 (global_sl_unlock)) [ LocInfoE loc_100 (&(LocInfoE loc_101 (global_lock))) ])) ;
        locinfo: loc_95 ;
        Return (LocInfoE loc_96 (use{PtrOp} (LocInfoE loc_97 ("ret"))))
      ]> ∅
    )
  }

  /- Definition of function [fork]. -/
  def impl_fork : function := {
    f_args := [
      ("fn", void*),
      ("arg", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_119 ;
        expr: (LocInfoE loc_119 (Call (LocInfoE loc_121 (use{PtrOp} (LocInfoE loc_122 ("fn")))) [ LocInfoE loc_123 (use{PtrOp} (LocInfoE loc_124 ("arg"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [test_thread_safe_alloc_fork_fn]. -/
  def impl_test_thread_safe_alloc_fork_fn (global_thread_safe_alloc : loc): function := {
    f_args := [
      ("num", void*)
    ],
    f_local_vars := [
      ("num_int", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "num_int" <-{ PtrOp }
          LocInfoE loc_135 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_135 (use{PtrOp} (LocInfoE loc_136 ("num"))))) ;
        locinfo: loc_128 ;
        expr: (LocInfoE loc_128 (Call (LocInfoE loc_130 (global_thread_safe_alloc)) [ LocInfoE loc_131 (use{IntOp size_t} (LocInfoE loc_133 (!{PtrOp} (LocInfoE loc_134 ("num_int"))))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [test_thread_safe_alloc]. -/
  def impl_test_thread_safe_alloc (global_param global_fork global_test_thread_safe_alloc_fork_fn global_thread_safe_alloc : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_141 ;
        LocInfoE loc_152 (global_param) <-{ IntOp size_t }
          LocInfoE loc_153 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_153 (i2v 5 i32))) ;
        locinfo: loc_142 ;
        expr: (LocInfoE loc_142 (Call (LocInfoE loc_148 (global_fork)) [ LocInfoE loc_149 (global_test_thread_safe_alloc_fork_fn) ,
        LocInfoE loc_150 (&(LocInfoE loc_151 (global_param))) ])) ;
        locinfo: loc_143 ;
        expr: (LocInfoE loc_143 (Call (LocInfoE loc_145 (global_thread_safe_alloc)) [ LocInfoE loc_146 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_146 (i2v 5 i32))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.paper_example_2_1.generated_code
