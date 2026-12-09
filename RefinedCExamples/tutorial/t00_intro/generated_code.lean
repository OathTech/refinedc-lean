import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t00_intro.generated_code
/- Generated from [tutorial/t00_intro.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "tutorial/t00_intro.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 47 2 47 19
  def loc_12 : location_info := LocationInfo file_1 51 2 60 3
  def loc_13 : location_info := LocationInfo file_1 61 2 61 12
  def loc_14 : location_info := LocationInfo file_1 61 9 61 11
  def loc_15 : location_info := LocationInfo file_1 61 10 61 11
  def loc_16 : location_info := LocationInfo file_1 51 15 60 3
  def loc_17 : location_info := LocationInfo file_1 52 4 52 28
  def loc_18 : location_info := LocationInfo file_1 53 4 59 5
  def loc_19 : location_info := LocationInfo file_1 53 20 55 5
  def loc_20 : location_info := LocationInfo file_1 54 6 54 15
  def loc_21 : location_info := LocationInfo file_1 54 13 54 14
  def loc_22 : location_info := LocationInfo file_1 54 13 54 14
  def loc_23 : location_info := LocationInfo file_1 55 11 59 5
  def loc_24 : location_info := LocationInfo file_1 55 26 57 7
  def loc_25 : location_info := LocationInfo file_1 56 6 56 16
  def loc_26 : location_info := LocationInfo file_1 56 6 56 7
  def loc_27 : location_info := LocationInfo file_1 56 10 56 15
  def loc_28 : location_info := LocationInfo file_1 56 10 56 11
  def loc_29 : location_info := LocationInfo file_1 56 10 56 11
  def loc_30 : location_info := LocationInfo file_1 56 14 56 15
  def loc_31 : location_info := LocationInfo file_1 57 13 59 5
  def loc_32 : location_info := LocationInfo file_1 58 6 58 12
  def loc_33 : location_info := LocationInfo file_1 58 6 58 7
  def loc_34 : location_info := LocationInfo file_1 58 10 58 11
  def loc_35 : location_info := LocationInfo file_1 58 10 58 11
  def loc_36 : location_info := LocationInfo file_1 55 15 55 24
  def loc_37 : location_info := LocationInfo file_1 55 15 55 20
  def loc_38 : location_info := LocationInfo file_1 55 15 55 20
  def loc_39 : location_info := LocationInfo file_1 55 15 55 20
  def loc_40 : location_info := LocationInfo file_1 55 15 55 17
  def loc_41 : location_info := LocationInfo file_1 55 15 55 17
  def loc_42 : location_info := LocationInfo file_1 55 18 55 19
  def loc_43 : location_info := LocationInfo file_1 55 18 55 19
  def loc_44 : location_info := LocationInfo file_1 55 23 55 24
  def loc_45 : location_info := LocationInfo file_1 55 23 55 24
  def loc_46 : location_info := LocationInfo file_1 53 8 53 18
  def loc_47 : location_info := LocationInfo file_1 53 8 53 13
  def loc_48 : location_info := LocationInfo file_1 53 8 53 13
  def loc_49 : location_info := LocationInfo file_1 53 8 53 13
  def loc_50 : location_info := LocationInfo file_1 53 8 53 10
  def loc_51 : location_info := LocationInfo file_1 53 8 53 10
  def loc_52 : location_info := LocationInfo file_1 53 11 53 12
  def loc_53 : location_info := LocationInfo file_1 53 11 53 12
  def loc_54 : location_info := LocationInfo file_1 53 17 53 18
  def loc_55 : location_info := LocationInfo file_1 53 17 53 18
  def loc_56 : location_info := LocationInfo file_1 52 12 52 27
  def loc_57 : location_info := LocationInfo file_1 52 12 52 13
  def loc_58 : location_info := LocationInfo file_1 52 12 52 13
  def loc_59 : location_info := LocationInfo file_1 52 16 52 27
  def loc_60 : location_info := LocationInfo file_1 52 16 52 23
  def loc_61 : location_info := LocationInfo file_1 52 17 52 18
  def loc_62 : location_info := LocationInfo file_1 52 17 52 18
  def loc_63 : location_info := LocationInfo file_1 52 21 52 22
  def loc_64 : location_info := LocationInfo file_1 52 21 52 22
  def loc_65 : location_info := LocationInfo file_1 52 26 52 27
  def loc_68 : location_info := LocationInfo file_1 51 8 51 13
  def loc_69 : location_info := LocationInfo file_1 51 8 51 9
  def loc_70 : location_info := LocationInfo file_1 51 8 51 9
  def loc_71 : location_info := LocationInfo file_1 51 12 51 13
  def loc_72 : location_info := LocationInfo file_1 51 12 51 13
  def loc_73 : location_info := LocationInfo file_1 47 17 47 18
  def loc_74 : location_info := LocationInfo file_1 47 17 47 18
  def loc_77 : location_info := LocationInfo file_1 47 10 47 11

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

  /- Definition of function [binary_search]. -/
  def impl_binary_search : function := {
    f_args := [
      ("xs", void*),
      ("n", it_layout i32),
      ("x", it_layout i32)
    ],
    f_local_vars := [
      ("r", it_layout i32),
      ("l", it_layout i32),
      ("k", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "l" <-{ IntOp i32 } LocInfoE loc_77 (i2v 0 i32) ;
        "r" <-{ IntOp i32 }
          LocInfoE loc_73 (use{IntOp i32} (LocInfoE loc_74 ("n"))) ;
        locinfo: loc_12 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_68 ;
        if{IntOp i32, none}: LocInfoE loc_68 ((LocInfoE loc_69 (use{IntOp i32} (LocInfoE loc_70 ("l")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_71 (use{IntOp i32} (LocInfoE loc_72 ("r")))))
        then
        Goto "#2"
        else
        locinfo: loc_13 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        "k" <-{ IntOp i32 }
          LocInfoE loc_56 ((LocInfoE loc_57 (use{IntOp i32} (LocInfoE loc_58 ("l")))) +{IntOp i32, IntOp i32} (LocInfoE loc_59 ((LocInfoE loc_60 ((LocInfoE loc_61 (use{IntOp i32} (LocInfoE loc_62 ("r")))) -{IntOp i32, IntOp i32} (LocInfoE loc_63 (use{IntOp i32} (LocInfoE loc_64 ("l")))))) /{IntOp i32, IntOp i32} (LocInfoE loc_65 (i2v 2 i32))))) ;
        locinfo: loc_46 ;
        if{IntOp i32, none}: LocInfoE loc_46 ((LocInfoE loc_47 (use{IntOp i32} (LocInfoE loc_49 ((LocInfoE loc_50 (!{PtrOp} (LocInfoE loc_51 ("xs")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_52 (use{IntOp i32} (LocInfoE loc_53 ("k")))))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_54 (use{IntOp i32} (LocInfoE loc_55 ("x")))))
        then
        locinfo: loc_20 ;
          Goto "#4"
        else
        locinfo: loc_36 ;
          Goto "#5"
      ]> (
      <[ "#3" :=
        locinfo: loc_13 ;
        Return (LocInfoE loc_14 (UnOp NegOp (IntOp i32) (LocInfoE loc_15 (i2v 1 i32))))
      ]> (
      <[ "#4" :=
        locinfo: loc_20 ;
        Return (LocInfoE loc_21 (use{IntOp i32} (LocInfoE loc_22 ("k"))))
      ]> (
      <[ "#5" :=
        locinfo: loc_36 ;
        if{IntOp i32, none}: LocInfoE loc_36 ((LocInfoE loc_37 (use{IntOp i32} (LocInfoE loc_39 ((LocInfoE loc_40 (!{PtrOp} (LocInfoE loc_41 ("xs")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_42 (use{IntOp i32} (LocInfoE loc_43 ("k")))))))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_44 (use{IntOp i32} (LocInfoE loc_45 ("x")))))
        then
        locinfo: loc_25 ;
          Goto "#6"
        else
        locinfo: loc_32 ;
          Goto "#7"
      ]> (
      <[ "#6" :=
        locinfo: loc_25 ;
        LocInfoE loc_26 ("l") <-{ IntOp i32 }
          LocInfoE loc_27 ((LocInfoE loc_28 (use{IntOp i32} (LocInfoE loc_29 ("k")))) +{IntOp i32, IntOp i32} (LocInfoE loc_30 (i2v 1 i32))) ;
        locinfo: loc_12 ;
        Goto "#1"
      ]> (
      <[ "#7" :=
        locinfo: loc_32 ;
        LocInfoE loc_33 ("r") <-{ IntOp i32 }
          LocInfoE loc_34 (use{IntOp i32} (LocInfoE loc_35 ("k"))) ;
        locinfo: loc_12 ;
        Goto "#1"
      ]> ∅)))))))
    )
  }
end code
end RefinedCExamples.tutorial.t00_intro.generated_code
