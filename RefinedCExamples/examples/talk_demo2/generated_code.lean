import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.talk_demo2.generated_code
/- Generated from [examples/talk_demo2.c]. -/
section code
  def file_0 : String := "include/assume.h"
  def file_1 : String := "examples/talk_demo2.c"
  def file_2 : String := "include/refinedc.h"
  def file_3 : String := "include/refinedc_malloc.h"
  def loc_2 : location_info := LocationInfo file_2 66 2 66 47
  def loc_3 : location_info := LocationInfo file_2 66 9 66 46
  def loc_4 : location_info := LocationInfo file_2 66 9 66 32
  def loc_5 : location_info := LocationInfo file_2 66 33 66 37
  def loc_6 : location_info := LocationInfo file_2 66 33 66 37
  def loc_7 : location_info := LocationInfo file_2 66 39 66 45
  def loc_8 : location_info := LocationInfo file_2 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 14 2 14 12
  def loc_12 : location_info := LocationInfo file_0 19 2 19 11
  def loc_13 : location_info := LocationInfo file_0 19 9 19 10
  def loc_14 : location_info := LocationInfo file_0 14 10 14 12
  def loc_15 : location_info := LocationInfo file_0 14 8 14 9
  def loc_18 : location_info := LocationInfo file_3 38 2 38 23
  def loc_19 : location_info := LocationInfo file_3 39 2 39 42
  def loc_20 : location_info := LocationInfo file_3 40 2 40 11
  def loc_21 : location_info := LocationInfo file_3 40 9 40 10
  def loc_22 : location_info := LocationInfo file_3 40 9 40 10
  def loc_23 : location_info := LocationInfo file_3 39 26 39 42
  def loc_24 : location_info := LocationInfo file_3 39 28 39 40
  def loc_25 : location_info := LocationInfo file_3 39 28 39 37
  def loc_26 : location_info := LocationInfo file_3 39 28 39 37
  def loc_27 : location_info := LocationInfo file_3 39 2 39 42
  def loc_28 : location_info := LocationInfo file_3 39 5 39 24
  def loc_29 : location_info := LocationInfo file_3 39 5 39 6
  def loc_30 : location_info := LocationInfo file_3 39 5 39 6
  def loc_31 : location_info := LocationInfo file_3 39 10 39 24
  def loc_32 : location_info := LocationInfo file_3 38 12 38 22
  def loc_33 : location_info := LocationInfo file_3 38 12 38 18
  def loc_34 : location_info := LocationInfo file_3 38 12 38 18
  def loc_35 : location_info := LocationInfo file_3 38 19 38 21
  def loc_36 : location_info := LocationInfo file_3 38 19 38 21
  def loc_41 : location_info := LocationInfo file_1 19 2 23 3
  def loc_42 : location_info := LocationInfo file_1 19 27 21 3
  def loc_43 : location_info := LocationInfo file_1 20 4 20 11
  def loc_44 : location_info := LocationInfo file_1 20 4 20 6
  def loc_45 : location_info := LocationInfo file_1 20 5 20 6
  def loc_46 : location_info := LocationInfo file_1 20 5 20 6
  def loc_47 : location_info := LocationInfo file_1 20 9 20 10
  def loc_48 : location_info := LocationInfo file_1 20 9 20 10
  def loc_49 : location_info := LocationInfo file_1 21 9 23 3
  def loc_50 : location_info := LocationInfo file_1 22 4 22 27
  def loc_51 : location_info := LocationInfo file_1 22 4 22 10
  def loc_52 : location_info := LocationInfo file_1 22 4 22 10
  def loc_53 : location_info := LocationInfo file_1 22 11 22 22
  def loc_54 : location_info := LocationInfo file_1 22 12 22 22
  def loc_55 : location_info := LocationInfo file_1 22 12 22 16
  def loc_56 : location_info := LocationInfo file_1 22 12 22 16
  def loc_57 : location_info := LocationInfo file_1 22 14 22 15
  def loc_58 : location_info := LocationInfo file_1 22 14 22 15
  def loc_59 : location_info := LocationInfo file_1 22 24 22 25
  def loc_60 : location_info := LocationInfo file_1 22 24 22 25
  def loc_61 : location_info := LocationInfo file_1 19 5 19 25
  def loc_62 : location_info := LocationInfo file_1 19 5 19 7
  def loc_63 : location_info := LocationInfo file_1 19 5 19 7
  def loc_64 : location_info := LocationInfo file_1 19 6 19 7
  def loc_65 : location_info := LocationInfo file_1 19 6 19 7
  def loc_66 : location_info := LocationInfo file_1 19 11 19 25
  def loc_69 : location_info := LocationInfo file_1 28 2 28 63
  def loc_70 : location_info := LocationInfo file_1 29 2 29 17
  def loc_71 : location_info := LocationInfo file_1 29 18 29 47
  def loc_72 : location_info := LocationInfo file_1 30 2 30 63
  def loc_73 : location_info := LocationInfo file_1 31 2 31 17
  def loc_74 : location_info := LocationInfo file_1 31 18 31 47
  def loc_75 : location_info := LocationInfo file_1 32 2 32 24
  def loc_76 : location_info := LocationInfo file_1 33 2 35 3
  def loc_77 : location_info := LocationInfo file_1 33 30 35 3
  def loc_78 : location_info := LocationInfo file_1 33 2 35 3
  def loc_79 : location_info := LocationInfo file_1 33 5 33 28
  def loc_80 : location_info := LocationInfo file_1 33 5 33 10
  def loc_81 : location_info := LocationInfo file_1 33 5 33 10
  def loc_82 : location_info := LocationInfo file_1 33 14 33 28
  def loc_83 : location_info := LocationInfo file_1 32 2 32 8
  def loc_84 : location_info := LocationInfo file_1 32 2 32 8
  def loc_85 : location_info := LocationInfo file_1 32 9 32 15
  def loc_86 : location_info := LocationInfo file_1 32 10 32 15
  def loc_87 : location_info := LocationInfo file_1 32 17 32 22
  def loc_88 : location_info := LocationInfo file_1 32 17 32 22
  def loc_89 : location_info := LocationInfo file_1 31 18 31 29
  def loc_90 : location_info := LocationInfo file_1 31 18 31 23
  def loc_91 : location_info := LocationInfo file_1 31 18 31 23
  def loc_92 : location_info := LocationInfo file_1 31 32 31 46
  def loc_93 : location_info := LocationInfo file_1 31 2 31 12
  def loc_94 : location_info := LocationInfo file_1 31 2 31 7
  def loc_95 : location_info := LocationInfo file_1 31 2 31 7
  def loc_96 : location_info := LocationInfo file_1 31 15 31 16
  def loc_97 : location_info := LocationInfo file_1 30 29 30 62
  def loc_98 : location_info := LocationInfo file_1 30 29 30 36
  def loc_99 : location_info := LocationInfo file_1 30 29 30 36
  def loc_100 : location_info := LocationInfo file_1 30 37 30 61
  def loc_103 : location_info := LocationInfo file_1 29 18 29 29
  def loc_104 : location_info := LocationInfo file_1 29 18 29 23
  def loc_105 : location_info := LocationInfo file_1 29 18 29 23
  def loc_106 : location_info := LocationInfo file_1 29 32 29 46
  def loc_107 : location_info := LocationInfo file_1 29 2 29 12
  def loc_108 : location_info := LocationInfo file_1 29 2 29 7
  def loc_109 : location_info := LocationInfo file_1 29 2 29 7
  def loc_110 : location_info := LocationInfo file_1 29 15 29 16
  def loc_111 : location_info := LocationInfo file_1 28 29 28 62
  def loc_112 : location_info := LocationInfo file_1 28 29 28 36
  def loc_113 : location_info := LocationInfo file_1 28 29 28 36
  def loc_114 : location_info := LocationInfo file_1 28 37 28 61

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

  /- Definition of function [safe_exit]. -/
  def impl_safe_exit : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_15 ;
        if{IntOp i32, none}: LocInfoE loc_15 (i2v 1 i32)
        then
        locinfo: loc_11 ;
          Goto "#2"
        else
        locinfo: loc_12 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_11 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_12 ;
        Return (LocInfoE loc_13 (i2v 0 i32))
      ]> ∅)))
    )
  }

  /- Definition of function [xmalloc]. -/
  def impl_xmalloc (global_malloc global_safe_exit : loc): function := {
    f_args := [
      ("sz", it_layout size_t)
    ],
    f_local_vars := [
      ("p", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "p" <-{ PtrOp }
          LocInfoE loc_32 (Call (LocInfoE loc_34 (global_malloc)) [ LocInfoE loc_35 (use{IntOp size_t} (LocInfoE loc_36 ("sz"))) ]) ;
        locinfo: loc_28 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_28 ((LocInfoE loc_29 (use{PtrOp} (LocInfoE loc_30 ("p")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_31 (NULL)))
        then
        locinfo: loc_24 ;
          Goto "#2"
        else
        locinfo: loc_20 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_20 ;
        Return (LocInfoE loc_21 (use{PtrOp} (LocInfoE loc_22 ("p"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_24 ;
        expr: (LocInfoE loc_24 (Call (LocInfoE loc_26 (global_safe_exit)) [  ])) ;
        locinfo: loc_20 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_20 ;
        Goto "#1"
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
        locinfo: loc_61 ;
        if{IntOp i32, none}: LocInfoE loc_61 ((LocInfoE loc_62 (use{PtrOp} (LocInfoE loc_64 (!{PtrOp} (LocInfoE loc_65 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_66 (NULL)))
        then
        locinfo: loc_43 ;
          Goto "#1"
        else
        locinfo: loc_50 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_43 ;
        LocInfoE loc_45 (!{PtrOp} (LocInfoE loc_46 ("l"))) <-{ PtrOp }
          LocInfoE loc_47 (use{PtrOp} (LocInfoE loc_48 ("k"))) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_50 ;
        expr: (LocInfoE loc_50 (Call (LocInfoE loc_52 (global_append)) [ LocInfoE loc_53 (&(LocInfoE loc_54 ((LocInfoE loc_55 (!{PtrOp} (LocInfoE loc_57 (!{PtrOp} (LocInfoE loc_58 ("l")))))) at{struct_list_node} "next"))) ,
        LocInfoE loc_59 (use{PtrOp} (LocInfoE loc_60 ("k"))) ])) ;
        Return (VOID)
      ]> ∅))
    )
  }

  /- Definition of function [test]. -/
  def impl_test (global_append global_xmalloc : loc): function := {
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
          LocInfoE loc_111 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_111 (Call (LocInfoE loc_113 (global_xmalloc)) [ LocInfoE loc_114 (i2v (layout_of struct_list_node).ly_size size_t) ]))) ;
        locinfo: loc_70 ;
        LocInfoE loc_107 ((LocInfoE loc_108 (!{PtrOp} (LocInfoE loc_109 ("node1")))) at{struct_list_node} "val") <-{ IntOp i32 }
          LocInfoE loc_110 (i2v 1 i32) ;
        locinfo: loc_71 ;
        LocInfoE loc_103 ((LocInfoE loc_104 (!{PtrOp} (LocInfoE loc_105 ("node1")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_106 (NULL) ;
        "node2" <-{ PtrOp }
          LocInfoE loc_97 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_97 (Call (LocInfoE loc_99 (global_xmalloc)) [ LocInfoE loc_100 (i2v (layout_of struct_list_node).ly_size size_t) ]))) ;
        locinfo: loc_73 ;
        LocInfoE loc_93 ((LocInfoE loc_94 (!{PtrOp} (LocInfoE loc_95 ("node2")))) at{struct_list_node} "val") <-{ IntOp i32 }
          LocInfoE loc_96 (i2v 2 i32) ;
        locinfo: loc_74 ;
        LocInfoE loc_89 ((LocInfoE loc_90 (!{PtrOp} (LocInfoE loc_91 ("node2")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_92 (NULL) ;
        locinfo: loc_75 ;
        expr: (LocInfoE loc_75 (Call (LocInfoE loc_84 (global_append)) [ LocInfoE loc_85 (&(LocInfoE loc_86 ("node1"))) ,
        LocInfoE loc_87 (use{PtrOp} (LocInfoE loc_88 ("node2"))) ])) ;
        locinfo: loc_79 ;
        if{IntOp i32, none}: LocInfoE loc_79 ((LocInfoE loc_80 (use{PtrOp} (LocInfoE loc_81 ("node1")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_82 (NULL)))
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
end RefinedCExamples.examples.talk_demo2.generated_code
