From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [examples/ocaml_runtime.c]. *)
Section code.
  Definition file_0 : string := "include/refinedc.h".
  Definition file_1 : string := "examples/ocaml_runtime.c".
  Definition loc_2 : location_info := LocationInfo file_0 89 2 89 47.
  Definition loc_3 : location_info := LocationInfo file_0 89 9 89 46.
  Definition loc_4 : location_info := LocationInfo file_0 89 9 89 32.
  Definition loc_5 : location_info := LocationInfo file_0 89 33 89 37.
  Definition loc_6 : location_info := LocationInfo file_0 89 33 89 37.
  Definition loc_7 : location_info := LocationInfo file_0 89 39 89 45.
  Definition loc_8 : location_info := LocationInfo file_0 89 39 89 45.
  Definition loc_11 : location_info := LocationInfo file_1 148 2 148 39.
  Definition loc_12 : location_info := LocationInfo file_1 149 2 149 30.
  Definition loc_13 : location_info := LocationInfo file_1 151 2 151 32.
  Definition loc_14 : location_info := LocationInfo file_1 152 2 152 57.
  Definition loc_15 : location_info := LocationInfo file_1 154 2 154 28.
  Definition loc_16 : location_info := LocationInfo file_1 155 2 155 28.
  Definition loc_17 : location_info := LocationInfo file_1 157 2 157 54.
  Definition loc_18 : location_info := LocationInfo file_1 158 2 158 28.
  Definition loc_19 : location_info := LocationInfo file_1 159 2 159 39.
  Definition loc_20 : location_info := LocationInfo file_1 159 9 159 37.
  Definition loc_21 : location_info := LocationInfo file_1 159 9 159 23.
  Definition loc_22 : location_info := LocationInfo file_1 159 9 159 23.
  Definition loc_23 : location_info := LocationInfo file_1 159 10 159 23.
  Definition loc_24 : location_info := LocationInfo file_1 159 10 159 23.
  Definition loc_25 : location_info := LocationInfo file_1 159 27 159 37.
  Definition loc_26 : location_info := LocationInfo file_1 158 9 158 26.
  Definition loc_27 : location_info := LocationInfo file_1 158 9 158 20.
  Definition loc_28 : location_info := LocationInfo file_1 158 10 158 14.
  Definition loc_29 : location_info := LocationInfo file_1 158 10 158 14.
  Definition loc_30 : location_info := LocationInfo file_1 158 18 158 19.
  Definition loc_31 : location_info := LocationInfo file_1 158 24 158 26.
  Definition loc_32 : location_info := LocationInfo file_1 157 33 157 53.
  Definition loc_33 : location_info := LocationInfo file_1 157 51 157 53.
  Definition loc_34 : location_info := LocationInfo file_1 157 51 157 53.
  Definition loc_37 : location_info := LocationInfo file_1 155 9 155 26.
  Definition loc_38 : location_info := LocationInfo file_1 155 10 155 20.
  Definition loc_39 : location_info := LocationInfo file_1 155 11 155 15.
  Definition loc_40 : location_info := LocationInfo file_1 155 11 155 15.
  Definition loc_41 : location_info := LocationInfo file_1 155 18 155 19.
  Definition loc_42 : location_info := LocationInfo file_1 155 24 155 25.
  Definition loc_43 : location_info := LocationInfo file_1 154 9 154 26.
  Definition loc_44 : location_info := LocationInfo file_1 154 10 154 20.
  Definition loc_45 : location_info := LocationInfo file_1 154 11 154 15.
  Definition loc_46 : location_info := LocationInfo file_1 154 11 154 15.
  Definition loc_47 : location_info := LocationInfo file_1 154 18 154 19.
  Definition loc_48 : location_info := LocationInfo file_1 154 24 154 25.
  Definition loc_49 : location_info := LocationInfo file_1 152 13 152 56.
  Definition loc_50 : location_info := LocationInfo file_1 152 14 152 51.
  Definition loc_51 : location_info := LocationInfo file_1 152 22 152 51.
  Definition loc_52 : location_info := LocationInfo file_1 152 24 152 44.
  Definition loc_53 : location_info := LocationInfo file_1 152 33 152 44.
  Definition loc_54 : location_info := LocationInfo file_1 152 33 152 44.
  Definition loc_55 : location_info := LocationInfo file_1 152 48 152 49.
  Definition loc_56 : location_info := LocationInfo file_1 152 54 152 55.
  Definition loc_59 : location_info := LocationInfo file_1 151 13 151 31.
  Definition loc_60 : location_info := LocationInfo file_1 151 21 151 31.
  Definition loc_61 : location_info := LocationInfo file_1 151 22 151 31.
  Definition loc_64 : location_info := LocationInfo file_1 149 27 149 29.
  Definition loc_67 : location_info := LocationInfo file_1 148 28 148 38.

  (* Definition of struct [__cerbty_unnamed_tag_520]. *)
  Program Definition struct___cerbty_unnamed_tag_520 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of function [copy_alloc_id]. *)
  Definition impl_copy_alloc_id : function := {|
    f_args := [
      ("to", it_layout uintptr_t);
      ("from", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 (CopyAllocId (IntOp uintptr_t) (LocInfoE loc_5 (use{IntOp uintptr_t} (LocInfoE loc_6 ("to")))) (LocInfoE loc_7 (use{PtrOp} (LocInfoE loc_8 ("from"))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [client]. *)
  Definition impl_client : function := {|
    f_args := [
    ];
    f_local_vars := [
      ("small_int", it_layout u32);
      ("large_int", it_layout u64);
      ("large_int_ptr", void*);
      ("v2", it_layout u64);
      ("v1", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "large_int" <-{ IntOp u64 }
          LocInfoE loc_67 (UnOp (CastOp $ IntOp u64) (IntOp u32) (LocInfoE loc_67 (i2v 3735928559 u32))) ;
        "small_int" <-{ IntOp u32 }
          LocInfoE loc_64 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_64 (i2v 42 i32))) ;
        "v1" <-{ IntOp u64 }
          LocInfoE loc_59 (UnOp (CastOp $ IntOp u64) (PtrOp) (LocInfoE loc_60 (&(LocInfoE loc_61 ("large_int"))))) ;
        "v2" <-{ IntOp u64 }
          LocInfoE loc_49 ((LocInfoE loc_50 (UnOp (CastOp $ IntOp u64) (IntOp u64) (LocInfoE loc_51 ((LocInfoE loc_52 (UnOp (CastOp $ IntOp u64) (IntOp u32) (LocInfoE loc_53 (use{IntOp u32} (LocInfoE loc_54 ("small_int")))))) <<{IntOp u64, IntOp u64} (LocInfoE loc_55 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_55 (i2v 1 i32)))))))) +{IntOp u64, IntOp u64} (LocInfoE loc_56 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_56 (i2v 1 i32))))) ;
        locinfo: loc_15 ;
        assert{IntOp i32}: (LocInfoE loc_43 ((LocInfoE loc_44 ((LocInfoE loc_45 (use{IntOp u64} (LocInfoE loc_46 ("v1")))) &{IntOp u64, IntOp u64} (LocInfoE loc_47 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_47 (i2v 1 i32)))))) ={IntOp u64, IntOp u64, i32} (LocInfoE loc_48 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_48 (i2v 0 i32)))))) ;
        locinfo: loc_16 ;
        assert{IntOp i32}: (LocInfoE loc_37 ((LocInfoE loc_38 ((LocInfoE loc_39 (use{IntOp u64} (LocInfoE loc_40 ("v2")))) &{IntOp u64, IntOp u64} (LocInfoE loc_41 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_41 (i2v 1 i32)))))) !={IntOp u64, IntOp u64, i32} (LocInfoE loc_42 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_42 (i2v 0 i32)))))) ;
        "large_int_ptr" <-{ PtrOp }
          LocInfoE loc_32 (UnOp (CastOp $ PtrOp) (IntOp u64) (LocInfoE loc_33 (use{IntOp u64} (LocInfoE loc_34 ("v1"))))) ;
        locinfo: loc_18 ;
        assert{IntOp i32}: (LocInfoE loc_26 ((LocInfoE loc_27 ((LocInfoE loc_28 (use{IntOp u64} (LocInfoE loc_29 ("v2")))) >>{IntOp u64, IntOp u64} (LocInfoE loc_30 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_30 (i2v 1 i32)))))) ={IntOp u64, IntOp u64, i32} (LocInfoE loc_31 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_31 (i2v 42 i32)))))) ;
        locinfo: loc_19 ;
        assert{IntOp i32}: (LocInfoE loc_20 ((LocInfoE loc_21 (use{IntOp u64} (LocInfoE loc_23 (!{PtrOp} (LocInfoE loc_24 ("large_int_ptr")))))) ={IntOp u64, IntOp u64, i32} (LocInfoE loc_25 (UnOp (CastOp $ IntOp u64) (IntOp u32) (LocInfoE loc_25 (i2v 3735928559 u32)))))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
