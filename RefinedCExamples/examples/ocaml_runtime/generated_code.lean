import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.ocaml_runtime.generated_code
/- Generated from [examples/ocaml_runtime.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/ocaml_runtime.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 40 2 40 39
  def loc_12 : location_info := LocationInfo file_1 41 2 41 30
  def loc_13 : location_info := LocationInfo file_1 43 2 43 32
  def loc_14 : location_info := LocationInfo file_1 44 2 44 57
  def loc_15 : location_info := LocationInfo file_1 46 2 46 28
  def loc_16 : location_info := LocationInfo file_1 47 2 47 28
  def loc_17 : location_info := LocationInfo file_1 49 2 49 54
  def loc_18 : location_info := LocationInfo file_1 50 2 50 28
  def loc_19 : location_info := LocationInfo file_1 51 2 51 39
  def loc_20 : location_info := LocationInfo file_1 51 9 51 37
  def loc_21 : location_info := LocationInfo file_1 51 9 51 23
  def loc_22 : location_info := LocationInfo file_1 51 9 51 23
  def loc_23 : location_info := LocationInfo file_1 51 10 51 23
  def loc_24 : location_info := LocationInfo file_1 51 10 51 23
  def loc_25 : location_info := LocationInfo file_1 51 27 51 37
  def loc_26 : location_info := LocationInfo file_1 50 9 50 26
  def loc_27 : location_info := LocationInfo file_1 50 9 50 20
  def loc_28 : location_info := LocationInfo file_1 50 10 50 14
  def loc_29 : location_info := LocationInfo file_1 50 10 50 14
  def loc_30 : location_info := LocationInfo file_1 50 18 50 19
  def loc_31 : location_info := LocationInfo file_1 50 24 50 26
  def loc_32 : location_info := LocationInfo file_1 49 33 49 53
  def loc_33 : location_info := LocationInfo file_1 49 51 49 53
  def loc_34 : location_info := LocationInfo file_1 49 51 49 53
  def loc_37 : location_info := LocationInfo file_1 47 9 47 26
  def loc_38 : location_info := LocationInfo file_1 47 10 47 20
  def loc_39 : location_info := LocationInfo file_1 47 11 47 15
  def loc_40 : location_info := LocationInfo file_1 47 11 47 15
  def loc_41 : location_info := LocationInfo file_1 47 18 47 19
  def loc_42 : location_info := LocationInfo file_1 47 24 47 25
  def loc_43 : location_info := LocationInfo file_1 46 9 46 26
  def loc_44 : location_info := LocationInfo file_1 46 10 46 20
  def loc_45 : location_info := LocationInfo file_1 46 11 46 15
  def loc_46 : location_info := LocationInfo file_1 46 11 46 15
  def loc_47 : location_info := LocationInfo file_1 46 18 46 19
  def loc_48 : location_info := LocationInfo file_1 46 24 46 25
  def loc_49 : location_info := LocationInfo file_1 44 13 44 56
  def loc_50 : location_info := LocationInfo file_1 44 14 44 51
  def loc_51 : location_info := LocationInfo file_1 44 22 44 51
  def loc_52 : location_info := LocationInfo file_1 44 24 44 44
  def loc_53 : location_info := LocationInfo file_1 44 33 44 44
  def loc_54 : location_info := LocationInfo file_1 44 33 44 44
  def loc_55 : location_info := LocationInfo file_1 44 48 44 49
  def loc_56 : location_info := LocationInfo file_1 44 54 44 55
  def loc_59 : location_info := LocationInfo file_1 43 13 43 31
  def loc_60 : location_info := LocationInfo file_1 43 21 43 31
  def loc_61 : location_info := LocationInfo file_1 43 22 43 31
  def loc_64 : location_info := LocationInfo file_1 41 27 41 29
  def loc_67 : location_info := LocationInfo file_1 40 28 40 38

  /- Definition of struct [__cerbty_unnamed_tag_37]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_37 : struct_layout := {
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

  /- Definition of function [client]. -/
  def impl_client : function := {
    f_args := [
    ],
    f_local_vars := [
      ("small_int", it_layout u32),
      ("large_int", it_layout u64),
      ("large_int_ptr", void*),
      ("v2", it_layout u64),
      ("v1", it_layout u64)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "large_int" <-{ IntOp u64 }
          LocInfoE loc_67 (UnOp (CastOp <| IntOp u64) (IntOp u32) (LocInfoE loc_67 (i2v 3735928559 u32))) ;
        "small_int" <-{ IntOp u32 }
          LocInfoE loc_64 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_64 (i2v 42 i32))) ;
        "v1" <-{ IntOp u64 }
          LocInfoE loc_59 (UnOp (CastOp <| IntOp u64) (PtrOp) (LocInfoE loc_60 (&(LocInfoE loc_61 ("large_int"))))) ;
        "v2" <-{ IntOp u64 }
          LocInfoE loc_49 ((LocInfoE loc_50 (UnOp (CastOp <| IntOp u64) (IntOp u64) (LocInfoE loc_51 ((LocInfoE loc_52 (UnOp (CastOp <| IntOp u64) (IntOp u32) (LocInfoE loc_53 (use{IntOp u32} (LocInfoE loc_54 ("small_int")))))) <<{IntOp u64, IntOp u64} (LocInfoE loc_55 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_55 (i2v 1 i32)))))))) +{IntOp u64, IntOp u64} (LocInfoE loc_56 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_56 (i2v 1 i32))))) ;
        locinfo: loc_15 ;
        assert{IntOp i32}: (LocInfoE loc_43 ((LocInfoE loc_44 ((LocInfoE loc_45 (use{IntOp u64} (LocInfoE loc_46 ("v1")))) &{IntOp u64, IntOp u64} (LocInfoE loc_47 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_47 (i2v 1 i32)))))) ={IntOp u64, IntOp u64, i32} (LocInfoE loc_48 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_48 (i2v 0 i32)))))) ;
        locinfo: loc_16 ;
        assert{IntOp i32}: (LocInfoE loc_37 ((LocInfoE loc_38 ((LocInfoE loc_39 (use{IntOp u64} (LocInfoE loc_40 ("v2")))) &{IntOp u64, IntOp u64} (LocInfoE loc_41 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_41 (i2v 1 i32)))))) !={IntOp u64, IntOp u64, i32} (LocInfoE loc_42 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_42 (i2v 0 i32)))))) ;
        "large_int_ptr" <-{ PtrOp }
          LocInfoE loc_32 (UnOp (CastOp <| PtrOp) (IntOp u64) (LocInfoE loc_33 (use{IntOp u64} (LocInfoE loc_34 ("v1"))))) ;
        locinfo: loc_18 ;
        assert{IntOp i32}: (LocInfoE loc_26 ((LocInfoE loc_27 ((LocInfoE loc_28 (use{IntOp u64} (LocInfoE loc_29 ("v2")))) >>{IntOp u64, IntOp u64} (LocInfoE loc_30 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_30 (i2v 1 i32)))))) ={IntOp u64, IntOp u64, i32} (LocInfoE loc_31 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_31 (i2v 42 i32)))))) ;
        locinfo: loc_19 ;
        assert{IntOp i32}: (LocInfoE loc_20 ((LocInfoE loc_21 (use{IntOp u64} (LocInfoE loc_23 (!{PtrOp} (LocInfoE loc_24 ("large_int_ptr")))))) ={IntOp u64, IntOp u64, i32} (LocInfoE loc_25 (UnOp (CastOp <| IntOp u64) (IntOp u32) (LocInfoE loc_25 (i2v 3735928559 u32)))))) ;
        Return (VOID)
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.ocaml_runtime.generated_code
