import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t01_basic.generated_code
/- Generated from [tutorial/t01_basic.c]. -/
section code
  def file_0 : String := "tutorial/t01_basic.c"
  def file_1 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_1 66 2 66 47
  def loc_3 : location_info := LocationInfo file_1 66 9 66 46
  def loc_4 : location_info := LocationInfo file_1 66 9 66 32
  def loc_5 : location_info := LocationInfo file_1 66 33 66 37
  def loc_6 : location_info := LocationInfo file_1 66 33 66 37
  def loc_7 : location_info := LocationInfo file_1 66 39 66 45
  def loc_8 : location_info := LocationInfo file_1 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 46 4 46 13
  def loc_12 : location_info := LocationInfo file_0 46 11 46 12
  def loc_13 : location_info := LocationInfo file_0 46 11 46 12
  def loc_16 : location_info := LocationInfo file_0 149 4 149 13
  def loc_17 : location_info := LocationInfo file_0 149 11 149 12
  def loc_18 : location_info := LocationInfo file_0 149 11 149 12
  def loc_21 : location_info := LocationInfo file_0 175 4 175 17
  def loc_22 : location_info := LocationInfo file_0 175 11 175 16
  def loc_23 : location_info := LocationInfo file_0 175 11 175 12
  def loc_24 : location_info := LocationInfo file_0 175 11 175 12
  def loc_25 : location_info := LocationInfo file_0 175 15 175 16
  def loc_28 : location_info := LocationInfo file_0 281 4 281 10
  def loc_29 : location_info := LocationInfo file_0 282 4 286 5
  def loc_30 : location_info := LocationInfo file_0 289 4 289 19
  def loc_31 : location_info := LocationInfo file_0 290 4 290 19
  def loc_32 : location_info := LocationInfo file_0 291 4 291 13
  def loc_33 : location_info := LocationInfo file_0 291 11 291 12
  def loc_34 : location_info := LocationInfo file_0 291 11 291 12
  def loc_35 : location_info := LocationInfo file_0 290 11 290 17
  def loc_36 : location_info := LocationInfo file_0 290 11 290 12
  def loc_37 : location_info := LocationInfo file_0 290 11 290 12
  def loc_38 : location_info := LocationInfo file_0 290 16 290 17
  def loc_39 : location_info := LocationInfo file_0 290 16 290 17
  def loc_40 : location_info := LocationInfo file_0 289 11 289 17
  def loc_41 : location_info := LocationInfo file_0 289 11 289 12
  def loc_42 : location_info := LocationInfo file_0 289 11 289 12
  def loc_43 : location_info := LocationInfo file_0 289 16 289 17
  def loc_44 : location_info := LocationInfo file_0 289 16 289 17
  def loc_45 : location_info := LocationInfo file_0 282 14 284 5
  def loc_46 : location_info := LocationInfo file_0 283 8 283 14
  def loc_47 : location_info := LocationInfo file_0 283 8 283 9
  def loc_48 : location_info := LocationInfo file_0 283 12 283 13
  def loc_49 : location_info := LocationInfo file_0 283 12 283 13
  def loc_50 : location_info := LocationInfo file_0 284 11 286 5
  def loc_51 : location_info := LocationInfo file_0 285 8 285 14
  def loc_52 : location_info := LocationInfo file_0 285 8 285 9
  def loc_53 : location_info := LocationInfo file_0 285 12 285 13
  def loc_54 : location_info := LocationInfo file_0 285 12 285 13
  def loc_55 : location_info := LocationInfo file_0 282 7 282 12
  def loc_56 : location_info := LocationInfo file_0 282 7 282 8
  def loc_57 : location_info := LocationInfo file_0 282 7 282 8
  def loc_58 : location_info := LocationInfo file_0 282 11 282 12
  def loc_59 : location_info := LocationInfo file_0 282 11 282 12
  def loc_62 : location_info := LocationInfo file_0 338 4 343 5
  def loc_63 : location_info := LocationInfo file_0 344 4 344 13
  def loc_64 : location_info := LocationInfo file_0 344 11 344 12
  def loc_65 : location_info := LocationInfo file_0 344 11 344 12
  def loc_66 : location_info := LocationInfo file_0 338 17 343 5
  def loc_67 : location_info := LocationInfo file_0 339 8 339 12
  def loc_68 : location_info := LocationInfo file_0 342 8 342 12
  def loc_69 : location_info := LocationInfo file_0 342 8 342 9
  def loc_70 : location_info := LocationInfo file_0 339 8 339 9
  def loc_71 : location_info := LocationInfo file_0 338 10 338 15
  def loc_72 : location_info := LocationInfo file_0 338 10 338 11
  def loc_73 : location_info := LocationInfo file_0 338 10 338 11
  def loc_74 : location_info := LocationInfo file_0 338 14 338 15
  def loc_77 : location_info := LocationInfo file_0 437 2 437 10
  def loc_78 : location_info := LocationInfo file_0 439 2 439 19
  def loc_79 : location_info := LocationInfo file_0 441 2 441 10
  def loc_80 : location_info := LocationInfo file_0 443 2 443 19
  def loc_81 : location_info := LocationInfo file_0 444 2 444 19
  def loc_82 : location_info := LocationInfo file_0 444 9 444 17
  def loc_83 : location_info := LocationInfo file_0 444 9 444 12
  def loc_84 : location_info := LocationInfo file_0 444 9 444 12
  def loc_85 : location_info := LocationInfo file_0 444 10 444 12
  def loc_86 : location_info := LocationInfo file_0 444 10 444 12
  def loc_87 : location_info := LocationInfo file_0 444 16 444 17
  def loc_88 : location_info := LocationInfo file_0 443 9 443 17
  def loc_89 : location_info := LocationInfo file_0 443 9 443 12
  def loc_90 : location_info := LocationInfo file_0 443 9 443 12
  def loc_91 : location_info := LocationInfo file_0 443 10 443 12
  def loc_92 : location_info := LocationInfo file_0 443 10 443 12
  def loc_93 : location_info := LocationInfo file_0 443 16 443 17
  def loc_94 : location_info := LocationInfo file_0 441 2 441 5
  def loc_95 : location_info := LocationInfo file_0 441 3 441 5
  def loc_96 : location_info := LocationInfo file_0 441 3 441 5
  def loc_97 : location_info := LocationInfo file_0 441 8 441 9
  def loc_98 : location_info := LocationInfo file_0 439 9 439 17
  def loc_99 : location_info := LocationInfo file_0 439 9 439 12
  def loc_100 : location_info := LocationInfo file_0 439 9 439 12
  def loc_101 : location_info := LocationInfo file_0 439 10 439 12
  def loc_102 : location_info := LocationInfo file_0 439 10 439 12
  def loc_103 : location_info := LocationInfo file_0 439 16 439 17
  def loc_104 : location_info := LocationInfo file_0 437 2 437 5
  def loc_105 : location_info := LocationInfo file_0 437 3 437 5
  def loc_106 : location_info := LocationInfo file_0 437 3 437 5
  def loc_107 : location_info := LocationInfo file_0 437 8 437 9
  def loc_110 : location_info := LocationInfo file_0 478 2 478 21
  def loc_111 : location_info := LocationInfo file_0 480 2 480 21
  def loc_112 : location_info := LocationInfo file_0 480 2 480 10
  def loc_113 : location_info := LocationInfo file_0 480 2 480 10
  def loc_114 : location_info := LocationInfo file_0 480 11 480 14
  def loc_115 : location_info := LocationInfo file_0 480 12 480 14
  def loc_116 : location_info := LocationInfo file_0 480 16 480 19
  def loc_117 : location_info := LocationInfo file_0 480 17 480 19
  def loc_118 : location_info := LocationInfo file_0 478 19 478 20
  def loc_121 : location_info := LocationInfo file_0 478 11 478 12
  def loc_126 : location_info := LocationInfo file_0 571 4 571 13
  def loc_127 : location_info := LocationInfo file_0 571 4 571 8
  def loc_128 : location_info := LocationInfo file_0 571 5 571 8
  def loc_129 : location_info := LocationInfo file_0 571 5 571 8
  def loc_130 : location_info := LocationInfo file_0 571 11 571 12
  def loc_133 : location_info := LocationInfo file_0 581 2 581 8
  def loc_134 : location_info := LocationInfo file_0 582 2 582 15
  def loc_135 : location_info := LocationInfo file_0 583 2 583 15
  def loc_136 : location_info := LocationInfo file_0 583 2 583 10
  def loc_137 : location_info := LocationInfo file_0 583 2 583 10
  def loc_138 : location_info := LocationInfo file_0 583 11 583 13
  def loc_139 : location_info := LocationInfo file_0 583 12 583 13
  def loc_140 : location_info := LocationInfo file_0 582 2 582 10
  def loc_141 : location_info := LocationInfo file_0 582 2 582 10
  def loc_142 : location_info := LocationInfo file_0 582 11 582 13
  def loc_143 : location_info := LocationInfo file_0 582 12 582 13
  def loc_146 : location_info := LocationInfo file_0 603 4 603 34
  def loc_147 : location_info := LocationInfo file_0 604 4 604 13
  def loc_148 : location_info := LocationInfo file_0 604 4 604 10
  def loc_149 : location_info := LocationInfo file_0 604 4 604 7
  def loc_150 : location_info := LocationInfo file_0 604 4 604 7
  def loc_151 : location_info := LocationInfo file_0 603 4 603 8
  def loc_152 : location_info := LocationInfo file_0 603 5 603 8
  def loc_153 : location_info := LocationInfo file_0 603 5 603 8
  def loc_154 : location_info := LocationInfo file_0 603 11 603 33
  def loc_155 : location_info := LocationInfo file_0 603 11 603 33
  def loc_157 : location_info := LocationInfo file_0 603 31 603 32

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [basic]. -/
  def struct_basic : struct_layout := {
    sl_members := [
      (some "a", it_layout i32),
      (some "b", it_layout i32)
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

  /- Definition of function [int_id]. -/
  def impl_int_id : function := {
    f_args := [
      ("a", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (LocInfoE loc_12 (use{IntOp i32} (LocInfoE loc_13 ("a"))))
      ]> ∅
    )
  }

  /- Definition of function [int_id2]. -/
  def impl_int_id2 : function := {
    f_args := [
      ("a", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_16 ;
        Return (LocInfoE loc_17 (use{IntOp i32} (LocInfoE loc_18 ("a"))))
      ]> ∅
    )
  }

  /- Definition of function [add1]. -/
  def impl_add1 : function := {
    f_args := [
      ("a", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_21 ;
        Return (LocInfoE loc_22 ((LocInfoE loc_23 (use{IntOp i32} (LocInfoE loc_24 ("a")))) +{IntOp i32, IntOp i32} (LocInfoE loc_25 (i2v 1 i32))))
      ]> ∅
    )
  }

  /- Definition of function [min]. -/
  def impl_min : function := {
    f_args := [
      ("a", it_layout i32),
      ("b", it_layout i32)
    ],
    f_local_vars := [
      ("r", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_55 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_55 ((LocInfoE loc_56 (use{IntOp i32} (LocInfoE loc_57 ("a")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_58 (use{IntOp i32} (LocInfoE loc_59 ("b")))))
        then
        locinfo: loc_46 ;
          Goto "#2"
        else
        locinfo: loc_51 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_30 ;
        assert{IntOp i32}: (LocInfoE loc_40 ((LocInfoE loc_41 (use{IntOp i32} (LocInfoE loc_42 ("r")))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_43 (use{IntOp i32} (LocInfoE loc_44 ("a")))))) ;
        locinfo: loc_31 ;
        assert{IntOp i32}: (LocInfoE loc_35 ((LocInfoE loc_36 (use{IntOp i32} (LocInfoE loc_37 ("r")))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_38 (use{IntOp i32} (LocInfoE loc_39 ("b")))))) ;
        locinfo: loc_32 ;
        Return (LocInfoE loc_33 (use{IntOp i32} (LocInfoE loc_34 ("r"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_46 ;
        LocInfoE loc_47 ("r") <-{ IntOp i32 }
          LocInfoE loc_48 (use{IntOp i32} (LocInfoE loc_49 ("a"))) ;
        locinfo: loc_30 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_51 ;
        LocInfoE loc_52 ("r") <-{ IntOp i32 }
          LocInfoE loc_53 (use{IntOp i32} (LocInfoE loc_54 ("b"))) ;
        locinfo: loc_30 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [looping_add]. -/
  def impl_looping_add : function := {
    f_args := [
      ("a", it_layout i32),
      ("b", it_layout i32)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_62 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_71 ;
        if{IntOp i32, none}: LocInfoE loc_71 ((LocInfoE loc_72 (use{IntOp i32} (LocInfoE loc_73 ("a")))) >{IntOp i32, IntOp i32, i32} (LocInfoE loc_74 (i2v 0 i32)))
        then
        locinfo: loc_67 ;
          Goto "#2"
        else
        locinfo: loc_63 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_67 ;
        LocInfoE loc_70 ("b") <-{ IntOp i32 }
          LocInfoE loc_67 ((LocInfoE loc_67 (use{IntOp i32} (LocInfoE loc_70 ("b")))) +{IntOp i32, IntOp i32} (LocInfoE loc_67 (i2v 1 i32))) ;
        locinfo: loc_68 ;
        LocInfoE loc_69 ("a") <-{ IntOp i32 }
          LocInfoE loc_68 ((LocInfoE loc_68 (use{IntOp i32} (LocInfoE loc_69 ("a")))) -{IntOp i32, IntOp i32} (LocInfoE loc_68 (i2v 1 i32))) ;
        locinfo: loc_62 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_63 ;
        Return (LocInfoE loc_64 (use{IntOp i32} (LocInfoE loc_65 ("b"))))
      ]> ∅)))
    )
  }

  /- Definition of function [int_ptrs]. -/
  def impl_int_ptrs : function := {
    f_args := [
      ("p1", void*),
      ("p2", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_77 ;
        LocInfoE loc_105 (!{PtrOp} (LocInfoE loc_106 ("p1"))) <-{ IntOp i32 }
          LocInfoE loc_107 (i2v 1 i32) ;
        locinfo: loc_78 ;
        assert{IntOp i32}: (LocInfoE loc_98 ((LocInfoE loc_99 (use{IntOp i32} (LocInfoE loc_101 (!{PtrOp} (LocInfoE loc_102 ("p1")))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_103 (i2v 1 i32)))) ;
        locinfo: loc_79 ;
        LocInfoE loc_95 (!{PtrOp} (LocInfoE loc_96 ("p2"))) <-{ IntOp i32 }
          LocInfoE loc_97 (i2v 2 i32) ;
        locinfo: loc_80 ;
        assert{IntOp i32}: (LocInfoE loc_88 ((LocInfoE loc_89 (use{IntOp i32} (LocInfoE loc_91 (!{PtrOp} (LocInfoE loc_92 ("p1")))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_93 (i2v 1 i32)))) ;
        locinfo: loc_81 ;
        assert{IntOp i32}: (LocInfoE loc_82 ((LocInfoE loc_83 (use{IntOp i32} (LocInfoE loc_85 (!{PtrOp} (LocInfoE loc_86 ("p2")))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_87 (i2v 2 i32)))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [call_int_ptrs]. -/
  def impl_call_int_ptrs (global_int_ptrs : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("p1", it_layout i32),
      ("p2", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "p1" <-{ IntOp i32 } LocInfoE loc_121 (i2v 0 i32) ;
        "p2" <-{ IntOp i32 } LocInfoE loc_118 (i2v 0 i32) ;
        locinfo: loc_111 ;
        expr: (LocInfoE loc_111 (Call (LocInfoE loc_113 (global_int_ptrs)) [ LocInfoE loc_114 (&(LocInfoE loc_115 ("p1"))) ,
        LocInfoE loc_116 (&(LocInfoE loc_117 ("p2"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [init_int]. -/
  def impl_init_int : function := {
    f_args := [
      ("out", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_126 ;
        LocInfoE loc_128 (!{PtrOp} (LocInfoE loc_129 ("out"))) <-{ IntOp i32 }
          LocInfoE loc_130 (i2v 1 i32) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [init_int_test]. -/
  def impl_init_int_test (global_init_int : loc): function := {
    f_args := [
      ("out", void*)
    ],
    f_local_vars := [
      ("i", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_134 ;
        expr: (LocInfoE loc_134 (Call (LocInfoE loc_141 (global_init_int)) [ LocInfoE loc_142 (&(LocInfoE loc_143 ("i"))) ])) ;
        locinfo: loc_135 ;
        expr: (LocInfoE loc_135 (Call (LocInfoE loc_137 (global_init_int)) [ LocInfoE loc_138 (&(LocInfoE loc_139 ("i"))) ])) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [struct_test]. -/
  def impl_struct_test : function := {
    f_args := [
      ("out", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_146 ;
        LocInfoE loc_152 (!{PtrOp} (LocInfoE loc_153 ("out"))) <-{ StructOp struct_basic ([ IntOp i32 , IntOp i32 ]) }
          StructInit struct_basic [
            ("a", (LocInfoE loc_157 (i2v 1 i32) : expr)) ,
            ("b", (i2v 0 i32 : expr))
          ] ;
        locinfo: loc_147 ;
        LocInfoE loc_148 ((LocInfoE loc_149 (!{PtrOp} (LocInfoE loc_150 ("out")))) at{struct_basic} "a") <-{ IntOp i32 }
          LocInfoE loc_147 ((LocInfoE loc_147 (use{IntOp i32} (LocInfoE loc_148 ((LocInfoE loc_149 (!{PtrOp} (LocInfoE loc_150 ("out")))) at{struct_basic} "a")))) +{IntOp i32, IntOp i32} (LocInfoE loc_147 (i2v 1 i32))) ;
        Return (VOID)
      ]> ∅
    )
  }
end code
end RefinedCExamples.tutorial.t01_basic.generated_code
