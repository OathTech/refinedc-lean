import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.malloc1.generated_code
/- Generated from [examples/malloc1.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/malloc1.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 54 4 54 17
  def loc_12 : location_info := LocationInfo file_1 55 4 55 29
  def loc_13 : location_info := LocationInfo file_1 56 4 56 31
  def loc_14 : location_info := LocationInfo file_1 57 4 57 29
  def loc_15 : location_info := LocationInfo file_1 57 4 57 11
  def loc_16 : location_info := LocationInfo file_1 57 4 57 5
  def loc_17 : location_info := LocationInfo file_1 57 4 57 5
  def loc_18 : location_info := LocationInfo file_1 57 14 57 28
  def loc_19 : location_info := LocationInfo file_1 56 4 56 17
  def loc_20 : location_info := LocationInfo file_1 56 4 56 5
  def loc_21 : location_info := LocationInfo file_1 56 4 56 5
  def loc_22 : location_info := LocationInfo file_1 56 20 56 30
  def loc_23 : location_info := LocationInfo file_1 56 20 56 30
  def loc_24 : location_info := LocationInfo file_1 55 4 55 16
  def loc_25 : location_info := LocationInfo file_1 55 4 55 5
  def loc_26 : location_info := LocationInfo file_1 55 4 55 5
  def loc_27 : location_info := LocationInfo file_1 55 19 55 28
  def loc_28 : location_info := LocationInfo file_1 55 19 55 28
  def loc_29 : location_info := LocationInfo file_1 54 4 54 12
  def loc_30 : location_info := LocationInfo file_1 54 4 54 5
  def loc_31 : location_info := LocationInfo file_1 54 4 54 5
  def loc_32 : location_info := LocationInfo file_1 54 15 54 16
  def loc_33 : location_info := LocationInfo file_1 54 15 54 16
  def loc_36 : location_info := LocationInfo file_1 67 4 67 23
  def loc_37 : location_info := LocationInfo file_1 68 4 68 12
  def loc_38 : location_info := LocationInfo file_1 69 4 83 5
  def loc_39 : location_info := LocationInfo file_1 69 35 74 5
  def loc_40 : location_info := LocationInfo file_1 70 8 70 20
  def loc_41 : location_info := LocationInfo file_1 71 8 71 26
  def loc_42 : location_info := LocationInfo file_1 72 8 72 14
  def loc_43 : location_info := LocationInfo file_1 73 8 73 17
  def loc_44 : location_info := LocationInfo file_1 73 15 73 16
  def loc_45 : location_info := LocationInfo file_1 73 15 73 16
  def loc_46 : location_info := LocationInfo file_1 72 8 72 9
  def loc_47 : location_info := LocationInfo file_1 72 12 72 13
  def loc_48 : location_info := LocationInfo file_1 72 12 72 13
  def loc_49 : location_info := LocationInfo file_1 71 8 71 15
  def loc_50 : location_info := LocationInfo file_1 71 8 71 9
  def loc_51 : location_info := LocationInfo file_1 71 8 71 9
  def loc_52 : location_info := LocationInfo file_1 71 18 71 25
  def loc_53 : location_info := LocationInfo file_1 71 18 71 25
  def loc_54 : location_info := LocationInfo file_1 71 18 71 19
  def loc_55 : location_info := LocationInfo file_1 71 18 71 19
  def loc_56 : location_info := LocationInfo file_1 70 8 70 9
  def loc_57 : location_info := LocationInfo file_1 70 12 70 19
  def loc_58 : location_info := LocationInfo file_1 70 12 70 19
  def loc_59 : location_info := LocationInfo file_1 70 12 70 13
  def loc_60 : location_info := LocationInfo file_1 70 12 70 13
  def loc_61 : location_info := LocationInfo file_1 74 11 83 5
  def loc_62 : location_info := LocationInfo file_1 75 8 82 9
  def loc_63 : location_info := LocationInfo file_1 75 42 77 9
  def loc_64 : location_info := LocationInfo file_1 76 12 76 34
  def loc_65 : location_info := LocationInfo file_1 76 19 76 33
  def loc_66 : location_info := LocationInfo file_1 77 15 82 9
  def loc_67 : location_info := LocationInfo file_1 78 12 78 25
  def loc_68 : location_info := LocationInfo file_1 79 12 79 48
  def loc_69 : location_info := LocationInfo file_1 80 12 80 56
  def loc_70 : location_info := LocationInfo file_1 81 12 81 21
  def loc_71 : location_info := LocationInfo file_1 81 19 81 20
  def loc_72 : location_info := LocationInfo file_1 81 19 81 20
  def loc_73 : location_info := LocationInfo file_1 80 12 80 24
  def loc_74 : location_info := LocationInfo file_1 80 12 80 13
  def loc_75 : location_info := LocationInfo file_1 80 12 80 13
  def loc_76 : location_info := LocationInfo file_1 80 27 80 55
  def loc_77 : location_info := LocationInfo file_1 80 27 80 39
  def loc_78 : location_info := LocationInfo file_1 80 27 80 39
  def loc_79 : location_info := LocationInfo file_1 80 27 80 28
  def loc_80 : location_info := LocationInfo file_1 80 27 80 28
  def loc_81 : location_info := LocationInfo file_1 80 42 80 55
  def loc_82 : location_info := LocationInfo file_1 80 42 80 55
  def loc_83 : location_info := LocationInfo file_1 80 42 80 43
  def loc_84 : location_info := LocationInfo file_1 80 42 80 43
  def loc_85 : location_info := LocationInfo file_1 79 12 79 20
  def loc_86 : location_info := LocationInfo file_1 79 12 79 13
  def loc_87 : location_info := LocationInfo file_1 79 12 79 13
  def loc_88 : location_info := LocationInfo file_1 79 23 79 47
  def loc_89 : location_info := LocationInfo file_1 79 23 79 31
  def loc_90 : location_info := LocationInfo file_1 79 23 79 31
  def loc_91 : location_info := LocationInfo file_1 79 23 79 24
  def loc_92 : location_info := LocationInfo file_1 79 23 79 24
  def loc_93 : location_info := LocationInfo file_1 79 34 79 47
  def loc_94 : location_info := LocationInfo file_1 79 34 79 47
  def loc_95 : location_info := LocationInfo file_1 79 34 79 35
  def loc_96 : location_info := LocationInfo file_1 79 34 79 35
  def loc_97 : location_info := LocationInfo file_1 78 12 78 13
  def loc_98 : location_info := LocationInfo file_1 78 16 78 24
  def loc_99 : location_info := LocationInfo file_1 78 16 78 24
  def loc_100 : location_info := LocationInfo file_1 78 16 78 17
  def loc_101 : location_info := LocationInfo file_1 78 16 78 17
  def loc_102 : location_info := LocationInfo file_1 75 12 75 40
  def loc_103 : location_info := LocationInfo file_1 75 12 75 25
  def loc_104 : location_info := LocationInfo file_1 75 12 75 25
  def loc_105 : location_info := LocationInfo file_1 75 12 75 13
  def loc_106 : location_info := LocationInfo file_1 75 12 75 13
  def loc_107 : location_info := LocationInfo file_1 75 28 75 40
  def loc_108 : location_info := LocationInfo file_1 75 28 75 40
  def loc_109 : location_info := LocationInfo file_1 75 28 75 29
  def loc_110 : location_info := LocationInfo file_1 75 28 75 29
  def loc_111 : location_info := LocationInfo file_1 69 8 69 33
  def loc_112 : location_info := LocationInfo file_1 69 8 69 15
  def loc_113 : location_info := LocationInfo file_1 69 8 69 15
  def loc_114 : location_info := LocationInfo file_1 69 8 69 9
  def loc_115 : location_info := LocationInfo file_1 69 8 69 9
  def loc_116 : location_info := LocationInfo file_1 69 19 69 33
  def loc_119 : location_info := LocationInfo file_1 91 4 91 27
  def loc_120 : location_info := LocationInfo file_1 93 4 93 22
  def loc_121 : location_info := LocationInfo file_1 94 4 94 16
  def loc_122 : location_info := LocationInfo file_1 94 4 94 11
  def loc_123 : location_info := LocationInfo file_1 94 4 94 5
  def loc_124 : location_info := LocationInfo file_1 94 4 94 5
  def loc_125 : location_info := LocationInfo file_1 94 14 94 15
  def loc_126 : location_info := LocationInfo file_1 94 14 94 15
  def loc_127 : location_info := LocationInfo file_1 93 4 93 11
  def loc_128 : location_info := LocationInfo file_1 93 4 93 5
  def loc_129 : location_info := LocationInfo file_1 93 4 93 5
  def loc_130 : location_info := LocationInfo file_1 93 14 93 21
  def loc_131 : location_info := LocationInfo file_1 93 14 93 21
  def loc_132 : location_info := LocationInfo file_1 93 14 93 15
  def loc_133 : location_info := LocationInfo file_1 93 14 93 15
  def loc_134 : location_info := LocationInfo file_1 91 25 91 26
  def loc_135 : location_info := LocationInfo file_1 91 25 91 26

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [freelist]. -/
  def struct_freelist : struct_layout := {
    sl_members := [
      (some "next", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [slab]. -/
  def struct_slab : struct_layout := {
    sl_members := [
      (some "chunksize", it_layout size_t),
      (some "entry_size", it_layout size_t),
      (some "chunk", void*),
      (some "free", void*)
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

  /- Definition of function [slab_init]. -/
  def impl_slab_init : function := {
    f_args := [
      ("s", void*),
      ("p", void*),
      ("chunksize", it_layout size_t),
      ("entry_size", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        LocInfoE loc_29 ((LocInfoE loc_30 (!{PtrOp} (LocInfoE loc_31 ("s")))) at{struct_slab} "chunk") <-{ PtrOp }
          LocInfoE loc_32 (use{PtrOp} (LocInfoE loc_33 ("p"))) ;
        locinfo: loc_12 ;
        LocInfoE loc_24 ((LocInfoE loc_25 (!{PtrOp} (LocInfoE loc_26 ("s")))) at{struct_slab} "chunksize") <-{ IntOp size_t }
          LocInfoE loc_27 (use{IntOp size_t} (LocInfoE loc_28 ("chunksize"))) ;
        locinfo: loc_13 ;
        LocInfoE loc_19 ((LocInfoE loc_20 (!{PtrOp} (LocInfoE loc_21 ("s")))) at{struct_slab} "entry_size") <-{ IntOp size_t }
          LocInfoE loc_22 (use{IntOp size_t} (LocInfoE loc_23 ("entry_size"))) ;
        locinfo: loc_14 ;
        LocInfoE loc_15 ((LocInfoE loc_16 (!{PtrOp} (LocInfoE loc_17 ("s")))) at{struct_slab} "free") <-{ PtrOp }
          LocInfoE loc_18 (NULL) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [slab_alloc]. -/
  def impl_slab_alloc : function := {
    f_args := [
      ("s", void*)
    ],
    f_local_vars := [
      ("r", void*),
      ("f", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_111 ;
        if{IntOp i32, none}: LocInfoE loc_111 ((LocInfoE loc_112 (use{PtrOp} (LocInfoE loc_113 ((LocInfoE loc_114 (!{PtrOp} (LocInfoE loc_115 ("s")))) at{struct_slab} "free")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_116 (NULL)))
        then
        locinfo: loc_40 ;
          Goto "#1"
        else
        locinfo: loc_102 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_40 ;
        LocInfoE loc_56 ("f") <-{ PtrOp }
          LocInfoE loc_57 (use{PtrOp} (LocInfoE loc_58 ((LocInfoE loc_59 (!{PtrOp} (LocInfoE loc_60 ("s")))) at{struct_slab} "free"))) ;
        locinfo: loc_41 ;
        LocInfoE loc_49 ((LocInfoE loc_50 (!{PtrOp} (LocInfoE loc_51 ("s")))) at{struct_slab} "free") <-{ PtrOp }
          LocInfoE loc_52 (use{PtrOp} (LocInfoE loc_53 ((LocInfoE loc_54 (!{PtrOp} (LocInfoE loc_55 ("f")))) at{struct_freelist} "next"))) ;
        locinfo: loc_42 ;
        LocInfoE loc_46 ("r") <-{ PtrOp }
          LocInfoE loc_47 (use{PtrOp} (LocInfoE loc_48 ("f"))) ;
        locinfo: loc_43 ;
        Return (LocInfoE loc_44 (use{PtrOp} (LocInfoE loc_45 ("r"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_102 ;
        if{IntOp i32, none}: LocInfoE loc_102 ((LocInfoE loc_103 (use{IntOp size_t} (LocInfoE loc_104 ((LocInfoE loc_105 (!{PtrOp} (LocInfoE loc_106 ("s")))) at{struct_slab} "entry_size")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_107 (use{IntOp size_t} (LocInfoE loc_108 ((LocInfoE loc_109 (!{PtrOp} (LocInfoE loc_110 ("s")))) at{struct_slab} "chunksize")))))
        then
        locinfo: loc_64 ;
          Goto "#3"
        else
        locinfo: loc_67 ;
          Goto "#4"
      ]> (
      <[ "#3" :=
        locinfo: loc_64 ;
        Return (LocInfoE loc_65 (NULL))
      ]> (
      <[ "#4" :=
        locinfo: loc_67 ;
        LocInfoE loc_97 ("r") <-{ PtrOp }
          LocInfoE loc_98 (use{PtrOp} (LocInfoE loc_99 ((LocInfoE loc_100 (!{PtrOp} (LocInfoE loc_101 ("s")))) at{struct_slab} "chunk"))) ;
        locinfo: loc_68 ;
        LocInfoE loc_85 ((LocInfoE loc_86 (!{PtrOp} (LocInfoE loc_87 ("s")))) at{struct_slab} "chunk") <-{ PtrOp }
          LocInfoE loc_88 ((LocInfoE loc_89 (use{PtrOp} (LocInfoE loc_90 ((LocInfoE loc_91 (!{PtrOp} (LocInfoE loc_92 ("s")))) at{struct_slab} "chunk")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_93 (use{IntOp size_t} (LocInfoE loc_94 ((LocInfoE loc_95 (!{PtrOp} (LocInfoE loc_96 ("s")))) at{struct_slab} "entry_size"))))) ;
        locinfo: loc_69 ;
        LocInfoE loc_73 ((LocInfoE loc_74 (!{PtrOp} (LocInfoE loc_75 ("s")))) at{struct_slab} "chunksize") <-{ IntOp size_t }
          LocInfoE loc_76 ((LocInfoE loc_77 (use{IntOp size_t} (LocInfoE loc_78 ((LocInfoE loc_79 (!{PtrOp} (LocInfoE loc_80 ("s")))) at{struct_slab} "chunksize")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_81 (use{IntOp size_t} (LocInfoE loc_82 ((LocInfoE loc_83 (!{PtrOp} (LocInfoE loc_84 ("s")))) at{struct_slab} "entry_size"))))) ;
        locinfo: loc_70 ;
        Return (LocInfoE loc_71 (use{PtrOp} (LocInfoE loc_72 ("r"))))
      ]> ∅))))
    )
  }

  /- Definition of function [slab_free]. -/
  def impl_slab_free : function := {
    f_args := [
      ("s", void*),
      ("x", void*)
    ],
    f_local_vars := [
      ("f", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "f" <-{ PtrOp }
          LocInfoE loc_134 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_134 (use{PtrOp} (LocInfoE loc_135 ("x"))))) ;
        locinfo: loc_120 ;
        LocInfoE loc_127 ((LocInfoE loc_128 (!{PtrOp} (LocInfoE loc_129 ("f")))) at{struct_freelist} "next") <-{ PtrOp }
          LocInfoE loc_130 (use{PtrOp} (LocInfoE loc_131 ((LocInfoE loc_132 (!{PtrOp} (LocInfoE loc_133 ("s")))) at{struct_slab} "free"))) ;
        locinfo: loc_121 ;
        LocInfoE loc_122 ((LocInfoE loc_123 (!{PtrOp} (LocInfoE loc_124 ("s")))) at{struct_slab} "free") <-{ PtrOp }
          LocInfoE loc_125 (use{PtrOp} (LocInfoE loc_126 ("f"))) ;
        Return (VOID)
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.malloc1.generated_code
