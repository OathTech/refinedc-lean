import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.talk_demo_alloc.generated_code
/- Generated from [examples/talk_demo_alloc.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/talk_demo_alloc.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 46 2 46 23
  def loc_12 : location_info := LocationInfo file_1 47 2 47 15
  def loc_13 : location_info := LocationInfo file_1 48 2 48 28
  def loc_14 : location_info := LocationInfo file_1 48 9 48 27
  def loc_15 : location_info := LocationInfo file_1 48 9 48 18
  def loc_16 : location_info := LocationInfo file_1 48 9 48 18
  def loc_17 : location_info := LocationInfo file_1 48 9 48 10
  def loc_18 : location_info := LocationInfo file_1 48 9 48 10
  def loc_19 : location_info := LocationInfo file_1 48 21 48 27
  def loc_20 : location_info := LocationInfo file_1 48 21 48 27
  def loc_21 : location_info := LocationInfo file_1 48 21 48 22
  def loc_22 : location_info := LocationInfo file_1 48 21 48 22
  def loc_23 : location_info := LocationInfo file_1 47 2 47 8
  def loc_24 : location_info := LocationInfo file_1 47 2 47 3
  def loc_25 : location_info := LocationInfo file_1 47 2 47 3
  def loc_26 : location_info := LocationInfo file_1 47 2 47 15
  def loc_27 : location_info := LocationInfo file_1 47 2 47 15
  def loc_28 : location_info := LocationInfo file_1 47 2 47 8
  def loc_29 : location_info := LocationInfo file_1 47 2 47 3
  def loc_30 : location_info := LocationInfo file_1 47 2 47 3
  def loc_31 : location_info := LocationInfo file_1 47 12 47 14
  def loc_32 : location_info := LocationInfo file_1 47 12 47 14
  def loc_33 : location_info := LocationInfo file_1 46 9 46 21
  def loc_34 : location_info := LocationInfo file_1 46 9 46 11
  def loc_35 : location_info := LocationInfo file_1 46 9 46 11
  def loc_36 : location_info := LocationInfo file_1 46 15 46 21
  def loc_37 : location_info := LocationInfo file_1 46 15 46 21
  def loc_38 : location_info := LocationInfo file_1 46 15 46 16
  def loc_39 : location_info := LocationInfo file_1 46 15 46 16
  def loc_42 : location_info := LocationInfo file_1 55 2 55 24
  def loc_43 : location_info := LocationInfo file_1 56 2 56 11
  def loc_44 : location_info := LocationInfo file_1 56 12 56 21
  def loc_45 : location_info := LocationInfo file_1 56 22 56 31
  def loc_46 : location_info := LocationInfo file_1 57 2 57 18
  def loc_47 : location_info := LocationInfo file_1 58 2 58 12
  def loc_48 : location_info := LocationInfo file_1 58 9 58 11
  def loc_49 : location_info := LocationInfo file_1 58 9 58 11
  def loc_50 : location_info := LocationInfo file_1 58 10 58 11
  def loc_51 : location_info := LocationInfo file_1 58 10 58 11
  def loc_52 : location_info := LocationInfo file_1 57 12 57 17
  def loc_53 : location_info := LocationInfo file_1 57 12 57 13
  def loc_54 : location_info := LocationInfo file_1 57 12 57 13
  def loc_55 : location_info := LocationInfo file_1 57 16 57 17
  def loc_58 : location_info := LocationInfo file_1 56 22 56 26
  def loc_59 : location_info := LocationInfo file_1 56 22 56 26
  def loc_60 : location_info := LocationInfo file_1 56 22 56 23
  def loc_61 : location_info := LocationInfo file_1 56 22 56 23
  def loc_62 : location_info := LocationInfo file_1 56 24 56 25
  def loc_63 : location_info := LocationInfo file_1 56 29 56 30
  def loc_64 : location_info := LocationInfo file_1 56 12 56 16
  def loc_65 : location_info := LocationInfo file_1 56 12 56 16
  def loc_66 : location_info := LocationInfo file_1 56 12 56 13
  def loc_67 : location_info := LocationInfo file_1 56 12 56 13
  def loc_68 : location_info := LocationInfo file_1 56 14 56 15
  def loc_69 : location_info := LocationInfo file_1 56 19 56 20
  def loc_70 : location_info := LocationInfo file_1 56 2 56 6
  def loc_71 : location_info := LocationInfo file_1 56 2 56 6
  def loc_72 : location_info := LocationInfo file_1 56 2 56 3
  def loc_73 : location_info := LocationInfo file_1 56 2 56 3
  def loc_74 : location_info := LocationInfo file_1 56 4 56 5
  def loc_75 : location_info := LocationInfo file_1 56 9 56 10
  def loc_76 : location_info := LocationInfo file_1 55 12 55 23
  def loc_77 : location_info := LocationInfo file_1 55 12 55 17
  def loc_78 : location_info := LocationInfo file_1 55 12 55 17
  def loc_79 : location_info := LocationInfo file_1 55 18 55 19
  def loc_80 : location_info := LocationInfo file_1 55 18 55 19
  def loc_81 : location_info := LocationInfo file_1 55 21 55 22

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
        locinfo: loc_11 ;
        assert{IntOp i32}: (LocInfoE loc_33 ((LocInfoE loc_34 (use{IntOp size_t} (LocInfoE loc_35 ("sz")))) ≤{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_36 (use{IntOp size_t} (LocInfoE loc_37 ((LocInfoE loc_38 (!{PtrOp} (LocInfoE loc_39 ("d")))) at{struct_mem_t} "len")))))) ;
        locinfo: loc_12 ;
        LocInfoE loc_23 ((LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ("d")))) at{struct_mem_t} "len") <-{ IntOp size_t }
          LocInfoE loc_26 ((LocInfoE loc_27 (use{IntOp size_t} (LocInfoE loc_28 ((LocInfoE loc_29 (!{PtrOp} (LocInfoE loc_30 ("d")))) at{struct_mem_t} "len")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_31 (use{IntOp size_t} (LocInfoE loc_32 ("sz"))))) ;
        locinfo: loc_13 ;
        Return (LocInfoE loc_14 ((LocInfoE loc_15 (use{PtrOp} (LocInfoE loc_16 ((LocInfoE loc_17 (!{PtrOp} (LocInfoE loc_18 ("d")))) at{struct_mem_t} "buffer")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_19 (use{IntOp size_t} (LocInfoE loc_20 ((LocInfoE loc_21 (!{PtrOp} (LocInfoE loc_22 ("d")))) at{struct_mem_t} "len"))))))
      ]> ∅
    )
  }

  /- Definition of function [client]. -/
  def impl_client (global_alloc : loc): function := {
    f_args := [
      ("d", void*)
    ],
    f_local_vars := [
      ("x", void*),
      ("a", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "a" <-{ PtrOp }
          LocInfoE loc_76 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_76 (Call (LocInfoE loc_78 (global_alloc)) [ LocInfoE loc_79 (use{PtrOp} (LocInfoE loc_80 ("d"))) ,
          LocInfoE loc_81 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_81 (i2v 3 i32))) ]))) ;
        locinfo: loc_43 ;
        LocInfoE loc_71 ((LocInfoE loc_72 (!{PtrOp} (LocInfoE loc_73 ("a")))) at_offset{it_layout u8, PtrOp, IntOp i32} (LocInfoE loc_74 (i2v 0 i32))) <-{ IntOp u8 }
          LocInfoE loc_75 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_75 (i2v 0 i32))) ;
        locinfo: loc_44 ;
        LocInfoE loc_65 ((LocInfoE loc_66 (!{PtrOp} (LocInfoE loc_67 ("a")))) at_offset{it_layout u8, PtrOp, IntOp i32} (LocInfoE loc_68 (i2v 1 i32))) <-{ IntOp u8 }
          LocInfoE loc_69 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_69 (i2v 1 i32))) ;
        locinfo: loc_45 ;
        LocInfoE loc_59 ((LocInfoE loc_60 (!{PtrOp} (LocInfoE loc_61 ("a")))) at_offset{it_layout u8, PtrOp, IntOp i32} (LocInfoE loc_62 (i2v 2 i32))) <-{ IntOp u8 }
          LocInfoE loc_63 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_63 (i2v 2 i32))) ;
        "x" <-{ PtrOp }
          LocInfoE loc_52 ((LocInfoE loc_53 (use{PtrOp} (LocInfoE loc_54 ("a")))) at_offset{it_layout u8, PtrOp, IntOp i32} (LocInfoE loc_55 (i2v 2 i32))) ;
        locinfo: loc_47 ;
        Return (LocInfoE loc_48 (use{IntOp u8} (LocInfoE loc_50 (!{PtrOp} (LocInfoE loc_51 ("x"))))))
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.talk_demo_alloc.generated_code
