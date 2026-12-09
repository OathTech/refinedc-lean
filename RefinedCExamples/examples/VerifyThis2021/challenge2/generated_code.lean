import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.VerifyThis2021.challenge2.generated_code
/- Generated from [examples/VerifyThis2021/challenge2.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/VerifyThis2021/challenge2.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 37 2 37 38
  def loc_12 : location_info := LocationInfo file_1 38 2 38 34
  def loc_13 : location_info := LocationInfo file_1 38 9 38 33
  def loc_14 : location_info := LocationInfo file_1 38 9 38 29
  def loc_15 : location_info := LocationInfo file_1 38 9 38 17
  def loc_16 : location_info := LocationInfo file_1 38 9 38 17
  def loc_17 : location_info := LocationInfo file_1 38 18 38 28
  def loc_18 : location_info := LocationInfo file_1 38 18 38 28
  def loc_19 : location_info := LocationInfo file_1 38 18 38 22
  def loc_20 : location_info := LocationInfo file_1 38 18 38 22
  def loc_21 : location_info := LocationInfo file_1 38 32 38 33
  def loc_22 : location_info := LocationInfo file_1 37 29 37 38
  def loc_23 : location_info := LocationInfo file_1 37 36 37 37
  def loc_24 : location_info := LocationInfo file_1 37 2 37 38
  def loc_25 : location_info := LocationInfo file_1 37 5 37 27
  def loc_26 : location_info := LocationInfo file_1 37 5 37 9
  def loc_27 : location_info := LocationInfo file_1 37 5 37 9
  def loc_28 : location_info := LocationInfo file_1 37 13 37 27
  def loc_31 : location_info := LocationInfo file_1 47 2 47 17
  def loc_32 : location_info := LocationInfo file_1 53 2 56 3
  def loc_33 : location_info := LocationInfo file_1 58 2 58 13
  def loc_34 : location_info := LocationInfo file_1 58 9 58 12
  def loc_35 : location_info := LocationInfo file_1 58 9 58 12
  def loc_36 : location_info := LocationInfo file_1 53 33 56 3
  def loc_37 : location_info := LocationInfo file_1 54 4 54 22
  def loc_38 : location_info := LocationInfo file_1 55 4 55 13
  def loc_39 : location_info := LocationInfo file_1 55 4 55 7
  def loc_40 : location_info := LocationInfo file_1 55 4 55 13
  def loc_41 : location_info := LocationInfo file_1 55 4 55 13
  def loc_42 : location_info := LocationInfo file_1 55 4 55 7
  def loc_43 : location_info := LocationInfo file_1 55 11 55 12
  def loc_44 : location_info := LocationInfo file_1 54 4 54 8
  def loc_45 : location_info := LocationInfo file_1 54 11 54 21
  def loc_46 : location_info := LocationInfo file_1 54 11 54 21
  def loc_47 : location_info := LocationInfo file_1 54 11 54 15
  def loc_48 : location_info := LocationInfo file_1 54 11 54 15
  def loc_49 : location_info := LocationInfo file_1 53 9 53 31
  def loc_50 : location_info := LocationInfo file_1 53 9 53 13
  def loc_51 : location_info := LocationInfo file_1 53 9 53 13
  def loc_52 : location_info := LocationInfo file_1 53 17 53 31
  def loc_53 : location_info := LocationInfo file_1 47 15 47 16
  def loc_58 : location_info := LocationInfo file_1 72 2 72 23
  def loc_59 : location_info := LocationInfo file_1 74 2 77 3
  def loc_60 : location_info := LocationInfo file_1 79 2 79 44
  def loc_61 : location_info := LocationInfo file_1 80 2 80 20
  def loc_62 : location_info := LocationInfo file_1 82 2 82 56
  def loc_63 : location_info := LocationInfo file_1 83 2 83 20
  def loc_64 : location_info := LocationInfo file_1 85 2 85 14
  def loc_65 : location_info := LocationInfo file_1 85 9 85 13
  def loc_66 : location_info := LocationInfo file_1 85 9 85 13
  def loc_67 : location_info := LocationInfo file_1 83 2 83 12
  def loc_68 : location_info := LocationInfo file_1 83 2 83 6
  def loc_69 : location_info := LocationInfo file_1 83 2 83 6
  def loc_70 : location_info := LocationInfo file_1 83 15 83 19
  def loc_71 : location_info := LocationInfo file_1 83 15 83 19
  def loc_72 : location_info := LocationInfo file_1 82 2 82 6
  def loc_73 : location_info := LocationInfo file_1 82 9 82 55
  def loc_74 : location_info := LocationInfo file_1 82 9 82 23
  def loc_75 : location_info := LocationInfo file_1 82 9 82 23
  def loc_76 : location_info := LocationInfo file_1 82 24 82 34
  def loc_77 : location_info := LocationInfo file_1 82 24 82 34
  def loc_78 : location_info := LocationInfo file_1 82 24 82 28
  def loc_79 : location_info := LocationInfo file_1 82 24 82 28
  def loc_80 : location_info := LocationInfo file_1 82 36 82 41
  def loc_81 : location_info := LocationInfo file_1 82 36 82 41
  def loc_82 : location_info := LocationInfo file_1 82 43 82 54
  def loc_83 : location_info := LocationInfo file_1 82 43 82 50
  def loc_84 : location_info := LocationInfo file_1 82 43 82 44
  def loc_85 : location_info := LocationInfo file_1 82 43 82 44
  def loc_86 : location_info := LocationInfo file_1 82 47 82 50
  def loc_87 : location_info := LocationInfo file_1 82 47 82 48
  def loc_88 : location_info := LocationInfo file_1 82 47 82 48
  def loc_89 : location_info := LocationInfo file_1 82 49 82 50
  def loc_90 : location_info := LocationInfo file_1 82 53 82 54
  def loc_91 : location_info := LocationInfo file_1 80 2 80 12
  def loc_92 : location_info := LocationInfo file_1 80 2 80 6
  def loc_93 : location_info := LocationInfo file_1 80 2 80 6
  def loc_94 : location_info := LocationInfo file_1 80 15 80 19
  def loc_95 : location_info := LocationInfo file_1 80 15 80 19
  def loc_96 : location_info := LocationInfo file_1 79 2 79 6
  def loc_97 : location_info := LocationInfo file_1 79 9 79 43
  def loc_98 : location_info := LocationInfo file_1 79 9 79 23
  def loc_99 : location_info := LocationInfo file_1 79 9 79 23
  def loc_100 : location_info := LocationInfo file_1 79 24 79 28
  def loc_101 : location_info := LocationInfo file_1 79 24 79 28
  def loc_102 : location_info := LocationInfo file_1 79 30 79 35
  def loc_103 : location_info := LocationInfo file_1 79 31 79 35
  def loc_104 : location_info := LocationInfo file_1 79 37 79 42
  def loc_105 : location_info := LocationInfo file_1 79 37 79 38
  def loc_106 : location_info := LocationInfo file_1 79 37 79 38
  def loc_107 : location_info := LocationInfo file_1 79 41 79 42
  def loc_108 : location_info := LocationInfo file_1 74 12 77 3
  def loc_109 : location_info := LocationInfo file_1 75 4 75 18
  def loc_110 : location_info := LocationInfo file_1 76 4 76 26
  def loc_111 : location_info := LocationInfo file_1 76 11 76 25
  def loc_112 : location_info := LocationInfo file_1 75 4 75 10
  def loc_113 : location_info := LocationInfo file_1 75 5 75 10
  def loc_114 : location_info := LocationInfo file_1 75 5 75 10
  def loc_115 : location_info := LocationInfo file_1 75 13 75 17
  def loc_116 : location_info := LocationInfo file_1 75 13 75 17
  def loc_117 : location_info := LocationInfo file_1 74 2 77 3
  def loc_118 : location_info := LocationInfo file_1 74 5 74 11
  def loc_119 : location_info := LocationInfo file_1 74 5 74 6
  def loc_120 : location_info := LocationInfo file_1 74 5 74 6
  def loc_121 : location_info := LocationInfo file_1 74 10 74 11
  def loc_124 : location_info := LocationInfo file_1 96 2 96 29
  def loc_125 : location_info := LocationInfo file_1 97 2 97 12
  def loc_126 : location_info := LocationInfo file_1 98 2 98 41
  def loc_127 : location_info := LocationInfo file_1 98 9 98 40
  def loc_128 : location_info := LocationInfo file_1 98 9 98 23
  def loc_129 : location_info := LocationInfo file_1 98 9 98 23
  def loc_130 : location_info := LocationInfo file_1 98 24 98 28
  def loc_131 : location_info := LocationInfo file_1 98 24 98 28
  def loc_132 : location_info := LocationInfo file_1 98 30 98 36
  def loc_133 : location_info := LocationInfo file_1 98 31 98 36
  def loc_134 : location_info := LocationInfo file_1 98 38 98 39
  def loc_135 : location_info := LocationInfo file_1 98 38 98 39
  def loc_136 : location_info := LocationInfo file_1 96 13 96 28
  def loc_137 : location_info := LocationInfo file_1 96 13 96 22
  def loc_138 : location_info := LocationInfo file_1 96 13 96 22
  def loc_139 : location_info := LocationInfo file_1 96 23 96 27
  def loc_140 : location_info := LocationInfo file_1 96 23 96 27

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [Node]. -/
  def struct_Node : struct_layout := {
    sl_members := [
      (some "data", it_layout i32),
      (none, Layout 4 0),
      (some "prev", void*),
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

  /- Definition of function [size_rec]. -/
  def impl_size_rec (global_size_rec : loc): function := {
    f_args := [
      ("head", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_25 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_25 ((LocInfoE loc_26 (use{PtrOp} (LocInfoE loc_27 ("head")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_28 (NULL)))
        then
        locinfo: loc_22 ;
          Goto "#2"
        else
        locinfo: loc_12 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_12 ;
        Return (LocInfoE loc_13 ((LocInfoE loc_14 (Call (LocInfoE loc_16 (global_size_rec)) [ LocInfoE loc_17 (use{PtrOp} (LocInfoE loc_18 ((LocInfoE loc_19 (!{PtrOp} (LocInfoE loc_20 ("head")))) at{struct_Node} "next"))) ])) +{IntOp size_t, IntOp size_t} (LocInfoE loc_21 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_21 (i2v 1 i32))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_22 ;
        Return (LocInfoE loc_23 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_23 (i2v 0 i32))))
      ]> (
      <[ "#3" :=
        locinfo: loc_12 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [size_iter]. -/
  def impl_size_iter : function := {
    f_args := [
      ("head", void*)
    ],
    f_local_vars := [
      ("len", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "len" <-{ IntOp size_t }
          LocInfoE loc_53 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_53 (i2v 0 i32))) ;
        locinfo: loc_32 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_49 ;
        if{IntOp i32, none}: LocInfoE loc_49 ((LocInfoE loc_50 (use{PtrOp} (LocInfoE loc_51 ("head")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_52 (NULL)))
        then
        locinfo: loc_37 ;
          Goto "#2"
        else
        locinfo: loc_33 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_37 ;
        LocInfoE loc_44 ("head") <-{ PtrOp }
          LocInfoE loc_45 (use{PtrOp} (LocInfoE loc_46 ((LocInfoE loc_47 (!{PtrOp} (LocInfoE loc_48 ("head")))) at{struct_Node} "next"))) ;
        locinfo: loc_38 ;
        LocInfoE loc_39 ("len") <-{ IntOp size_t }
          LocInfoE loc_40 ((LocInfoE loc_41 (use{IntOp size_t} (LocInfoE loc_42 ("len")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_43 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_43 (i2v 1 i32))))) ;
        locinfo: loc_32 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_33 ;
        Return (LocInfoE loc_34 (use{IntOp size_t} (LocInfoE loc_35 ("len"))))
      ]> ∅)))
    )
  }

  /- Definition of function [dll_to_bst_rec]. -/
  def impl_dll_to_bst_rec (global_dll_to_bst_rec : loc): function := {
    f_args := [
      ("head", void*),
      ("right", void*),
      ("n", it_layout size_t)
    ],
    f_local_vars := [
      ("left", void*),
      ("temp", void*),
      ("root", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_118 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_118 ((LocInfoE loc_119 (use{IntOp size_t} (LocInfoE loc_120 ("n")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_121 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_121 (i2v 0 i32)))))
        then
        locinfo: loc_109 ;
          Goto "#2"
        else
        locinfo: loc_60 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_60 ;
        LocInfoE loc_96 ("left") <-{ PtrOp }
          LocInfoE loc_97 (Call (LocInfoE loc_99 (global_dll_to_bst_rec)) [ LocInfoE loc_100 (use{PtrOp} (LocInfoE loc_101 ("head"))) ,
          LocInfoE loc_102 (&(LocInfoE loc_103 ("root"))) ,
          LocInfoE loc_104 ((LocInfoE loc_105 (use{IntOp size_t} (LocInfoE loc_106 ("n")))) /{IntOp size_t, IntOp size_t} (LocInfoE loc_107 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_107 (i2v 2 i32))))) ]) ;
        locinfo: loc_61 ;
        LocInfoE loc_91 ((LocInfoE loc_92 (!{PtrOp} (LocInfoE loc_93 ("root")))) at{struct_Node} "prev") <-{ PtrOp }
          LocInfoE loc_94 (use{PtrOp} (LocInfoE loc_95 ("left"))) ;
        locinfo: loc_62 ;
        LocInfoE loc_72 ("temp") <-{ PtrOp }
          LocInfoE loc_73 (Call (LocInfoE loc_75 (global_dll_to_bst_rec)) [ LocInfoE loc_76 (use{PtrOp} (LocInfoE loc_77 ((LocInfoE loc_78 (!{PtrOp} (LocInfoE loc_79 ("root")))) at{struct_Node} "next"))) ,
          LocInfoE loc_80 (use{PtrOp} (LocInfoE loc_81 ("right"))) ,
          LocInfoE loc_82 ((LocInfoE loc_83 ((LocInfoE loc_84 (use{IntOp size_t} (LocInfoE loc_85 ("n")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_86 ((LocInfoE loc_87 (use{IntOp size_t} (LocInfoE loc_88 ("n")))) /{IntOp size_t, IntOp size_t} (LocInfoE loc_89 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_89 (i2v 2 i32)))))))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_90 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_90 (i2v 1 i32))))) ]) ;
        locinfo: loc_63 ;
        LocInfoE loc_67 ((LocInfoE loc_68 (!{PtrOp} (LocInfoE loc_69 ("root")))) at{struct_Node} "next") <-{ PtrOp }
          LocInfoE loc_70 (use{PtrOp} (LocInfoE loc_71 ("temp"))) ;
        locinfo: loc_64 ;
        Return (LocInfoE loc_65 (use{PtrOp} (LocInfoE loc_66 ("root"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_109 ;
        LocInfoE loc_113 (!{PtrOp} (LocInfoE loc_114 ("right"))) <-{ PtrOp }
          LocInfoE loc_115 (use{PtrOp} (LocInfoE loc_116 ("head"))) ;
        locinfo: loc_110 ;
        Return (LocInfoE loc_111 (NULL))
      ]> (
      <[ "#3" :=
        locinfo: loc_60 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [dll_to_bst]. -/
  def impl_dll_to_bst (global_dll_to_bst_rec global_size_iter : loc): function := {
    f_args := [
      ("head", void*)
    ],
    f_local_vars := [
      ("right", void*),
      ("n", it_layout size_t)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "n" <-{ IntOp size_t }
          LocInfoE loc_136 (Call (LocInfoE loc_138 (global_size_iter)) [ LocInfoE loc_139 (use{PtrOp} (LocInfoE loc_140 ("head"))) ]) ;
        locinfo: loc_126 ;
        Return (LocInfoE loc_127 (Call (LocInfoE loc_129 (global_dll_to_bst_rec)) [ LocInfoE loc_130 (use{PtrOp} (LocInfoE loc_131 ("head"))) ,
               LocInfoE loc_132 (&(LocInfoE loc_133 ("right"))) ,
               LocInfoE loc_134 (use{IntOp size_t} (LocInfoE loc_135 ("n"))) ]))
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.VerifyThis2021.challenge2.generated_code
