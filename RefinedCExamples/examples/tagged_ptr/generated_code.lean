import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.tagged_ptr.generated_code
/- Generated from [examples/tagged_ptr.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/tagged_ptr.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 29 2 29 30
  def loc_12 : location_info := LocationInfo file_1 30 2 30 45
  def loc_13 : location_info := LocationInfo file_1 31 2 31 11
  def loc_14 : location_info := LocationInfo file_1 31 9 31 10
  def loc_15 : location_info := LocationInfo file_1 31 9 31 10
  def loc_16 : location_info := LocationInfo file_1 30 20 30 44
  def loc_17 : location_info := LocationInfo file_1 30 20 30 21
  def loc_18 : location_info := LocationInfo file_1 30 20 30 21
  def loc_19 : location_info := LocationInfo file_1 30 24 30 44
  def loc_20 : location_info := LocationInfo file_1 30 25 30 39
  def loc_21 : location_info := LocationInfo file_1 30 26 30 30
  def loc_22 : location_info := LocationInfo file_1 30 34 30 38
  def loc_23 : location_info := LocationInfo file_1 30 42 30 43
  def loc_26 : location_info := LocationInfo file_1 29 16 29 29
  def loc_27 : location_info := LocationInfo file_1 29 28 29 29
  def loc_28 : location_info := LocationInfo file_1 29 28 29 29
  def loc_33 : location_info := LocationInfo file_1 40 2 40 30
  def loc_34 : location_info := LocationInfo file_1 41 2 41 53
  def loc_35 : location_info := LocationInfo file_1 42 2 42 36
  def loc_36 : location_info := LocationInfo file_1 43 2 43 11
  def loc_37 : location_info := LocationInfo file_1 43 9 43 10
  def loc_38 : location_info := LocationInfo file_1 43 9 43 10
  def loc_39 : location_info := LocationInfo file_1 42 12 42 35
  def loc_40 : location_info := LocationInfo file_1 42 12 42 25
  def loc_41 : location_info := LocationInfo file_1 42 12 42 25
  def loc_42 : location_info := LocationInfo file_1 42 26 42 31
  def loc_43 : location_info := LocationInfo file_1 42 26 42 31
  def loc_44 : location_info := LocationInfo file_1 42 33 42 34
  def loc_45 : location_info := LocationInfo file_1 42 33 42 34
  def loc_48 : location_info := LocationInfo file_1 41 20 41 52
  def loc_49 : location_info := LocationInfo file_1 41 20 41 48
  def loc_50 : location_info := LocationInfo file_1 41 21 41 22
  def loc_51 : location_info := LocationInfo file_1 41 21 41 22
  def loc_52 : location_info := LocationInfo file_1 41 25 41 47
  def loc_53 : location_info := LocationInfo file_1 41 27 41 47
  def loc_54 : location_info := LocationInfo file_1 41 28 41 42
  def loc_55 : location_info := LocationInfo file_1 41 29 41 33
  def loc_56 : location_info := LocationInfo file_1 41 37 41 41
  def loc_57 : location_info := LocationInfo file_1 41 45 41 46
  def loc_58 : location_info := LocationInfo file_1 41 51 41 52
  def loc_59 : location_info := LocationInfo file_1 41 51 41 52
  def loc_62 : location_info := LocationInfo file_1 40 16 40 29
  def loc_63 : location_info := LocationInfo file_1 40 28 40 29
  def loc_64 : location_info := LocationInfo file_1 40 28 40 29
  def loc_69 : location_info := LocationInfo file_1 51 2 51 19
  def loc_70 : location_info := LocationInfo file_1 51 9 51 18
  def loc_71 : location_info := LocationInfo file_1 51 9 51 12
  def loc_72 : location_info := LocationInfo file_1 51 9 51 12
  def loc_73 : location_info := LocationInfo file_1 51 13 51 14
  def loc_74 : location_info := LocationInfo file_1 51 13 51 14
  def loc_75 : location_info := LocationInfo file_1 51 16 51 17
  def loc_78 : location_info := LocationInfo file_1 59 2 59 30
  def loc_79 : location_info := LocationInfo file_1 60 2 60 50
  def loc_80 : location_info := LocationInfo file_1 60 9 60 49
  def loc_81 : location_info := LocationInfo file_1 60 9 60 22
  def loc_82 : location_info := LocationInfo file_1 60 9 60 22
  def loc_83 : location_info := LocationInfo file_1 60 23 60 45
  def loc_84 : location_info := LocationInfo file_1 60 23 60 24
  def loc_85 : location_info := LocationInfo file_1 60 23 60 24
  def loc_86 : location_info := LocationInfo file_1 60 27 60 45
  def loc_87 : location_info := LocationInfo file_1 60 27 60 28
  def loc_88 : location_info := LocationInfo file_1 60 27 60 28
  def loc_89 : location_info := LocationInfo file_1 60 31 60 45
  def loc_90 : location_info := LocationInfo file_1 60 32 60 36
  def loc_91 : location_info := LocationInfo file_1 60 40 60 44
  def loc_92 : location_info := LocationInfo file_1 60 47 60 48
  def loc_93 : location_info := LocationInfo file_1 60 47 60 48
  def loc_94 : location_info := LocationInfo file_1 59 16 59 29
  def loc_95 : location_info := LocationInfo file_1 59 28 59 29
  def loc_96 : location_info := LocationInfo file_1 59 28 59 29
  def loc_101 : location_info := LocationInfo file_1 65 2 65 15
  def loc_102 : location_info := LocationInfo file_1 67 2 67 24
  def loc_103 : location_info := LocationInfo file_1 68 2 68 26
  def loc_104 : location_info := LocationInfo file_1 70 2 70 36
  def loc_105 : location_info := LocationInfo file_1 71 2 71 13
  def loc_106 : location_info := LocationInfo file_1 71 9 71 12
  def loc_107 : location_info := LocationInfo file_1 71 9 71 12
  def loc_108 : location_info := LocationInfo file_1 71 10 71 12
  def loc_109 : location_info := LocationInfo file_1 71 10 71 12
  def loc_110 : location_info := LocationInfo file_1 70 15 70 35
  def loc_111 : location_info := LocationInfo file_1 70 26 70 35
  def loc_112 : location_info := LocationInfo file_1 70 26 70 31
  def loc_113 : location_info := LocationInfo file_1 70 26 70 31
  def loc_114 : location_info := LocationInfo file_1 70 32 70 34
  def loc_115 : location_info := LocationInfo file_1 70 32 70 34
  def loc_118 : location_info := LocationInfo file_1 68 9 68 24
  def loc_119 : location_info := LocationInfo file_1 68 9 68 19
  def loc_120 : location_info := LocationInfo file_1 68 9 68 15
  def loc_121 : location_info := LocationInfo file_1 68 9 68 15
  def loc_122 : location_info := LocationInfo file_1 68 16 68 18
  def loc_123 : location_info := LocationInfo file_1 68 16 68 18
  def loc_124 : location_info := LocationInfo file_1 68 23 68 24
  def loc_125 : location_info := LocationInfo file_1 67 13 67 23
  def loc_126 : location_info := LocationInfo file_1 67 13 67 16
  def loc_127 : location_info := LocationInfo file_1 67 13 67 16
  def loc_128 : location_info := LocationInfo file_1 67 17 67 19
  def loc_129 : location_info := LocationInfo file_1 67 18 67 19
  def loc_130 : location_info := LocationInfo file_1 67 21 67 22
  def loc_133 : location_info := LocationInfo file_1 65 13 65 14
  def loc_138 : location_info := LocationInfo file_1 80 2 80 30
  def loc_139 : location_info := LocationInfo file_1 81 2 81 33
  def loc_140 : location_info := LocationInfo file_1 81 9 81 32
  def loc_141 : location_info := LocationInfo file_1 81 9 81 27
  def loc_142 : location_info := LocationInfo file_1 81 9 81 10
  def loc_143 : location_info := LocationInfo file_1 81 9 81 10
  def loc_144 : location_info := LocationInfo file_1 81 13 81 27
  def loc_145 : location_info := LocationInfo file_1 81 14 81 18
  def loc_146 : location_info := LocationInfo file_1 81 22 81 26
  def loc_147 : location_info := LocationInfo file_1 81 31 81 32
  def loc_148 : location_info := LocationInfo file_1 80 16 80 29
  def loc_149 : location_info := LocationInfo file_1 80 28 80 29
  def loc_150 : location_info := LocationInfo file_1 80 28 80 29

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

  /- Definition of function [tag_of]. -/
  def impl_tag_of : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t),
      ("t", it_layout u8)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_26 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_27 (use{PtrOp} (LocInfoE loc_28 ("p"))))) ;
        "t" <-{ IntOp u8 }
          LocInfoE loc_16 (UnOp (CastOp <| IntOp u8) (IntOp uintptr_t) (LocInfoE loc_16 ((LocInfoE loc_17 (use{IntOp uintptr_t} (LocInfoE loc_18 ("i")))) &{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_19 (UnOp (CastOp <| IntOp uintptr_t) (IntOp u64) (LocInfoE loc_19 ((LocInfoE loc_20 ((LocInfoE loc_21 (i2v 1 u64)) <<{IntOp u64, IntOp u64} (LocInfoE loc_22 (i2v 3 u64)))) -{IntOp u64, IntOp u64} (LocInfoE loc_23 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_23 (i2v 1 i32))))))))))) ;
        locinfo: loc_13 ;
        Return (LocInfoE loc_14 (use{IntOp u8} (LocInfoE loc_15 ("t"))))
      ]> ∅
    )
  }

  /- Definition of function [tag]. -/
  def impl_tag (global_copy_alloc_id : loc): function := {
    f_args := [
      ("p", void*),
      ("t", it_layout u8)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t),
      ("new_i", it_layout uintptr_t),
      ("q", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_62 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_63 (use{PtrOp} (LocInfoE loc_64 ("p"))))) ;
        "new_i" <-{ IntOp uintptr_t }
          LocInfoE loc_48 ((LocInfoE loc_49 ((LocInfoE loc_50 (use{IntOp uintptr_t} (LocInfoE loc_51 ("i")))) &{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_52 (UnOp (CastOp <| IntOp uintptr_t) (IntOp u64) (LocInfoE loc_52 (UnOp NotIntOp (IntOp u64) (LocInfoE loc_53 ((LocInfoE loc_54 ((LocInfoE loc_55 (i2v 1 u64)) <<{IntOp u64, IntOp u64} (LocInfoE loc_56 (i2v 3 u64)))) -{IntOp u64, IntOp u64} (LocInfoE loc_57 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_57 (i2v 1 i32)))))))))))) |{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_58 (UnOp (CastOp <| IntOp uintptr_t) (IntOp u8) (LocInfoE loc_58 (use{IntOp u8} (LocInfoE loc_59 ("t"))))))) ;
        "q" <-{ PtrOp }
          LocInfoE loc_39 (Call (LocInfoE loc_41 (global_copy_alloc_id)) [ LocInfoE loc_42 (use{IntOp uintptr_t} (LocInfoE loc_43 ("new_i"))) ,
          LocInfoE loc_44 (use{PtrOp} (LocInfoE loc_45 ("p"))) ]) ;
        locinfo: loc_36 ;
        Return (LocInfoE loc_37 (use{PtrOp} (LocInfoE loc_38 ("q"))))
      ]> ∅
    )
  }

  /- Definition of function [untag]. -/
  def impl_untag (global_tag : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_69 ;
        Return (LocInfoE loc_70 (Call (LocInfoE loc_72 (global_tag)) [ LocInfoE loc_73 (use{PtrOp} (LocInfoE loc_74 ("p"))) ,
               LocInfoE loc_75 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_75 (i2v 0 i32))) ]))
      ]> ∅
    )
  }

  /- Definition of function [untag2]. -/
  def impl_untag2 (global_copy_alloc_id : loc): function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_94 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_95 (use{PtrOp} (LocInfoE loc_96 ("p"))))) ;
        locinfo: loc_79 ;
        Return (LocInfoE loc_80 (Call (LocInfoE loc_82 (global_copy_alloc_id)) [ LocInfoE loc_83 ((LocInfoE loc_84 (use{IntOp uintptr_t} (LocInfoE loc_85 ("i")))) -{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_86 ((LocInfoE loc_87 (use{IntOp uintptr_t} (LocInfoE loc_88 ("i")))) %{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_89 (UnOp (CastOp <| IntOp uintptr_t) (IntOp u64) (LocInfoE loc_89 ((LocInfoE loc_90 (i2v 1 u64)) <<{IntOp u64, IntOp u64} (LocInfoE loc_91 (i2v 3 u64))))))))) ,
               LocInfoE loc_92 (use{PtrOp} (LocInfoE loc_93 ("p"))) ]))
      ]> ∅
    )
  }

  /- Definition of function [test]. -/
  def impl_test (global_tag global_tag_of global_untag : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("tp", void*),
      ("x", it_layout size_t),
      ("px", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "x" <-{ IntOp size_t }
          LocInfoE loc_133 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_133 (i2v 0 i32))) ;
        "tp" <-{ PtrOp }
          LocInfoE loc_125 (Call (LocInfoE loc_127 (global_tag)) [ LocInfoE loc_128 (&(LocInfoE loc_129 ("x"))) ,
          LocInfoE loc_130 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_130 (i2v 1 i32))) ]) ;
        locinfo: loc_103 ;
        assert{IntOp i32}: (LocInfoE loc_118 ((LocInfoE loc_119 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_119 (Call (LocInfoE loc_121 (global_tag_of)) [ LocInfoE loc_122 (use{PtrOp} (LocInfoE loc_123 ("tp"))) ])))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_124 (i2v 1 i32)))) ;
        "px" <-{ PtrOp }
          LocInfoE loc_110 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_111 (Call (LocInfoE loc_113 (global_untag)) [ LocInfoE loc_114 (use{PtrOp} (LocInfoE loc_115 ("tp"))) ]))) ;
        locinfo: loc_105 ;
        Return (LocInfoE loc_106 (use{IntOp size_t} (LocInfoE loc_108 (!{PtrOp} (LocInfoE loc_109 ("px"))))))
      ]> ∅
    )
  }

  /- Definition of function [is_aligned]. -/
  def impl_is_aligned : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("i", it_layout uintptr_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp uintptr_t }
          LocInfoE loc_148 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_149 (use{PtrOp} (LocInfoE loc_150 ("p"))))) ;
        locinfo: loc_139 ;
        Return (LocInfoE loc_140 ((LocInfoE loc_141 ((LocInfoE loc_142 (use{IntOp uintptr_t} (LocInfoE loc_143 ("i")))) %{IntOp uintptr_t, IntOp uintptr_t} (LocInfoE loc_144 (UnOp (CastOp <| IntOp uintptr_t) (IntOp u64) (LocInfoE loc_144 ((LocInfoE loc_145 (i2v 1 u64)) <<{IntOp u64, IntOp u64} (LocInfoE loc_146 (i2v 3 u64)))))))) ={IntOp uintptr_t, IntOp uintptr_t, i32} (LocInfoE loc_147 (UnOp (CastOp <| IntOp uintptr_t) (IntOp i32) (LocInfoE loc_147 (i2v 0 i32))))))
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.tagged_ptr.generated_code
