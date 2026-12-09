import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_code
/- Generated from [tutorial/VerifyThis/t03_ownership_and_refinements.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "tutorial/VerifyThis/t03_ownership_and_refinements.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 34 2 38 3
  def loc_12 : location_info := LocationInfo file_1 34 27 36 3
  def loc_13 : location_info := LocationInfo file_1 35 4 35 11
  def loc_14 : location_info := LocationInfo file_1 35 4 35 6
  def loc_15 : location_info := LocationInfo file_1 35 5 35 6
  def loc_16 : location_info := LocationInfo file_1 35 5 35 6
  def loc_17 : location_info := LocationInfo file_1 35 9 35 10
  def loc_18 : location_info := LocationInfo file_1 35 9 35 10
  def loc_19 : location_info := LocationInfo file_1 36 9 38 3
  def loc_20 : location_info := LocationInfo file_1 37 4 37 27
  def loc_21 : location_info := LocationInfo file_1 37 4 37 10
  def loc_22 : location_info := LocationInfo file_1 37 4 37 10
  def loc_23 : location_info := LocationInfo file_1 37 11 37 22
  def loc_24 : location_info := LocationInfo file_1 37 12 37 22
  def loc_25 : location_info := LocationInfo file_1 37 12 37 16
  def loc_26 : location_info := LocationInfo file_1 37 12 37 16
  def loc_27 : location_info := LocationInfo file_1 37 14 37 15
  def loc_28 : location_info := LocationInfo file_1 37 14 37 15
  def loc_29 : location_info := LocationInfo file_1 37 24 37 25
  def loc_30 : location_info := LocationInfo file_1 37 24 37 25
  def loc_31 : location_info := LocationInfo file_1 34 5 34 25
  def loc_32 : location_info := LocationInfo file_1 34 5 34 7
  def loc_33 : location_info := LocationInfo file_1 34 5 34 7
  def loc_34 : location_info := LocationInfo file_1 34 6 34 7
  def loc_35 : location_info := LocationInfo file_1 34 6 34 7
  def loc_36 : location_info := LocationInfo file_1 34 11 34 25
  def loc_39 : location_info := LocationInfo file_1 43 2 43 62
  def loc_40 : location_info := LocationInfo file_1 44 2 44 17
  def loc_41 : location_info := LocationInfo file_1 44 18 44 47
  def loc_42 : location_info := LocationInfo file_1 45 2 45 62
  def loc_43 : location_info := LocationInfo file_1 46 2 46 17
  def loc_44 : location_info := LocationInfo file_1 46 18 46 47
  def loc_45 : location_info := LocationInfo file_1 47 2 47 24
  def loc_46 : location_info := LocationInfo file_1 48 2 50 3
  def loc_47 : location_info := LocationInfo file_1 48 30 50 3
  def loc_48 : location_info := LocationInfo file_1 49 4 49 28
  def loc_49 : location_info := LocationInfo file_1 49 11 49 26
  def loc_50 : location_info := LocationInfo file_1 49 11 49 21
  def loc_51 : location_info := LocationInfo file_1 49 11 49 21
  def loc_52 : location_info := LocationInfo file_1 49 11 49 16
  def loc_53 : location_info := LocationInfo file_1 49 11 49 16
  def loc_54 : location_info := LocationInfo file_1 49 25 49 26
  def loc_55 : location_info := LocationInfo file_1 48 2 50 3
  def loc_56 : location_info := LocationInfo file_1 48 5 48 28
  def loc_57 : location_info := LocationInfo file_1 48 5 48 10
  def loc_58 : location_info := LocationInfo file_1 48 5 48 10
  def loc_59 : location_info := LocationInfo file_1 48 14 48 28
  def loc_60 : location_info := LocationInfo file_1 47 2 47 8
  def loc_61 : location_info := LocationInfo file_1 47 2 47 8
  def loc_62 : location_info := LocationInfo file_1 47 9 47 15
  def loc_63 : location_info := LocationInfo file_1 47 10 47 15
  def loc_64 : location_info := LocationInfo file_1 47 17 47 22
  def loc_65 : location_info := LocationInfo file_1 47 17 47 22
  def loc_66 : location_info := LocationInfo file_1 46 18 46 29
  def loc_67 : location_info := LocationInfo file_1 46 18 46 23
  def loc_68 : location_info := LocationInfo file_1 46 18 46 23
  def loc_69 : location_info := LocationInfo file_1 46 32 46 46
  def loc_70 : location_info := LocationInfo file_1 46 2 46 12
  def loc_71 : location_info := LocationInfo file_1 46 2 46 7
  def loc_72 : location_info := LocationInfo file_1 46 2 46 7
  def loc_73 : location_info := LocationInfo file_1 46 15 46 16
  def loc_74 : location_info := LocationInfo file_1 45 29 45 61
  def loc_75 : location_info := LocationInfo file_1 45 29 45 35
  def loc_76 : location_info := LocationInfo file_1 45 29 45 35
  def loc_77 : location_info := LocationInfo file_1 45 36 45 60
  def loc_80 : location_info := LocationInfo file_1 44 18 44 29
  def loc_81 : location_info := LocationInfo file_1 44 18 44 23
  def loc_82 : location_info := LocationInfo file_1 44 18 44 23
  def loc_83 : location_info := LocationInfo file_1 44 32 44 46
  def loc_84 : location_info := LocationInfo file_1 44 2 44 12
  def loc_85 : location_info := LocationInfo file_1 44 2 44 7
  def loc_86 : location_info := LocationInfo file_1 44 2 44 7
  def loc_87 : location_info := LocationInfo file_1 44 15 44 16
  def loc_88 : location_info := LocationInfo file_1 43 29 43 61
  def loc_89 : location_info := LocationInfo file_1 43 29 43 35
  def loc_90 : location_info := LocationInfo file_1 43 29 43 35
  def loc_91 : location_info := LocationInfo file_1 43 36 43 60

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
          LocInfoE loc_88 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_88 (Call (LocInfoE loc_90 (global_talloc)) [ LocInfoE loc_91 (i2v (layout_of struct_list_node).ly_size size_t) ]))) ;
        locinfo: loc_40 ;
        LocInfoE loc_84 ((LocInfoE loc_85 (!{PtrOp} (LocInfoE loc_86 ("node1")))) at{struct_list_node} "val") <-{ IntOp i32 }
          LocInfoE loc_87 (i2v 1 i32) ;
        locinfo: loc_41 ;
        LocInfoE loc_80 ((LocInfoE loc_81 (!{PtrOp} (LocInfoE loc_82 ("node1")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_83 (NULL) ;
        "node2" <-{ PtrOp }
          LocInfoE loc_74 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_74 (Call (LocInfoE loc_76 (global_talloc)) [ LocInfoE loc_77 (i2v (layout_of struct_list_node).ly_size size_t) ]))) ;
        locinfo: loc_43 ;
        LocInfoE loc_70 ((LocInfoE loc_71 (!{PtrOp} (LocInfoE loc_72 ("node2")))) at{struct_list_node} "val") <-{ IntOp i32 }
          LocInfoE loc_73 (i2v 2 i32) ;
        locinfo: loc_44 ;
        LocInfoE loc_66 ((LocInfoE loc_67 (!{PtrOp} (LocInfoE loc_68 ("node2")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_69 (NULL) ;
        locinfo: loc_45 ;
        expr: (LocInfoE loc_45 (Call (LocInfoE loc_61 (global_append)) [ LocInfoE loc_62 (&(LocInfoE loc_63 ("node1"))) ,
        LocInfoE loc_64 (use{PtrOp} (LocInfoE loc_65 ("node2"))) ])) ;
        locinfo: loc_56 ;
        if{IntOp i32, none}: LocInfoE loc_56 ((LocInfoE loc_57 (use{PtrOp} (LocInfoE loc_58 ("node1")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_59 (NULL)))
        then
        locinfo: loc_48 ;
          Goto "#1"
        else
        Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_48 ;
        assert{IntOp i32}: (LocInfoE loc_49 ((LocInfoE loc_50 (use{IntOp i32} (LocInfoE loc_51 ((LocInfoE loc_52 (!{PtrOp} (LocInfoE loc_53 ("node1")))) at{struct_list_node} "val")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_54 (i2v 1 i32)))) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        Return (VOID)
      ]> ∅))
    )
  }
end code
end RefinedCExamples.tutorial.VerifyThis.t03_ownership_and_refinements.generated_code
