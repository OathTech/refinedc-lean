From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [examples/paper_example_2_2.c]. *)
Section code.
  Definition file_0 : string := "include/refinedc.h".
  Definition file_1 : string := "examples/paper_example_2_2.c".
  Definition loc_2 : location_info := LocationInfo file_0 118 2 118 47.
  Definition loc_3 : location_info := LocationInfo file_0 118 9 118 46.
  Definition loc_4 : location_info := LocationInfo file_0 118 9 118 32.
  Definition loc_5 : location_info := LocationInfo file_0 118 33 118 37.
  Definition loc_6 : location_info := LocationInfo file_0 118 33 118 37.
  Definition loc_7 : location_info := LocationInfo file_0 118 39 118 45.
  Definition loc_8 : location_info := LocationInfo file_0 118 39 118 45.
  Definition loc_11 : location_info := LocationInfo file_1 273 2 273 23.
  Definition loc_12 : location_info := LocationInfo file_1 279 2 282 3.
  Definition loc_13 : location_info := LocationInfo file_1 283 2 283 24.
  Definition loc_14 : location_info := LocationInfo file_1 284 2 284 19.
  Definition loc_15 : location_info := LocationInfo file_1 284 20 284 39.
  Definition loc_16 : location_info := LocationInfo file_1 285 2 285 15.
  Definition loc_17 : location_info := LocationInfo file_1 285 2 285 6.
  Definition loc_18 : location_info := LocationInfo file_1 285 3 285 6.
  Definition loc_19 : location_info := LocationInfo file_1 285 3 285 6.
  Definition loc_20 : location_info := LocationInfo file_1 285 9 285 14.
  Definition loc_21 : location_info := LocationInfo file_1 285 9 285 14.
  Definition loc_22 : location_info := LocationInfo file_1 284 20 284 31.
  Definition loc_23 : location_info := LocationInfo file_1 284 20 284 25.
  Definition loc_24 : location_info := LocationInfo file_1 284 20 284 25.
  Definition loc_25 : location_info := LocationInfo file_1 284 34 284 38.
  Definition loc_26 : location_info := LocationInfo file_1 284 34 284 38.
  Definition loc_27 : location_info := LocationInfo file_1 284 35 284 38.
  Definition loc_28 : location_info := LocationInfo file_1 284 35 284 38.
  Definition loc_29 : location_info := LocationInfo file_1 284 2 284 13.
  Definition loc_30 : location_info := LocationInfo file_1 284 2 284 7.
  Definition loc_31 : location_info := LocationInfo file_1 284 2 284 7.
  Definition loc_32 : location_info := LocationInfo file_1 284 16 284 18.
  Definition loc_33 : location_info := LocationInfo file_1 284 16 284 18.
  Definition loc_34 : location_info := LocationInfo file_1 283 19 283 23.
  Definition loc_35 : location_info := LocationInfo file_1 283 19 283 23.
  Definition loc_38 : location_info := LocationInfo file_1 279 32 282 3.
  Definition loc_39 : location_info := LocationInfo file_1 280 4 280 33.
  Definition loc_40 : location_info := LocationInfo file_1 281 4 281 24.
  Definition loc_41 : location_info := LocationInfo file_1 281 4 281 7.
  Definition loc_42 : location_info := LocationInfo file_1 281 10 281 23.
  Definition loc_43 : location_info := LocationInfo file_1 281 11 281 23.
  Definition loc_44 : location_info := LocationInfo file_1 281 11 281 17.
  Definition loc_45 : location_info := LocationInfo file_1 281 11 281 17.
  Definition loc_46 : location_info := LocationInfo file_1 281 13 281 16.
  Definition loc_47 : location_info := LocationInfo file_1 281 13 281 16.
  Definition loc_48 : location_info := LocationInfo file_1 280 27 280 33.
  Definition loc_49 : location_info := LocationInfo file_1 280 4 280 33.
  Definition loc_50 : location_info := LocationInfo file_1 280 7 280 25.
  Definition loc_51 : location_info := LocationInfo file_1 280 7 280 9.
  Definition loc_52 : location_info := LocationInfo file_1 280 7 280 9.
  Definition loc_53 : location_info := LocationInfo file_1 280 13 280 25.
  Definition loc_54 : location_info := LocationInfo file_1 280 13 280 25.
  Definition loc_55 : location_info := LocationInfo file_1 280 13 280 19.
  Definition loc_56 : location_info := LocationInfo file_1 280 13 280 19.
  Definition loc_57 : location_info := LocationInfo file_1 280 15 280 18.
  Definition loc_58 : location_info := LocationInfo file_1 280 15 280 18.
  Definition loc_59 : location_info := LocationInfo file_1 279 8 279 30.
  Definition loc_60 : location_info := LocationInfo file_1 279 8 279 12.
  Definition loc_61 : location_info := LocationInfo file_1 279 8 279 12.
  Definition loc_62 : location_info := LocationInfo file_1 279 9 279 12.
  Definition loc_63 : location_info := LocationInfo file_1 279 9 279 12.
  Definition loc_64 : location_info := LocationInfo file_1 279 16 279 30.
  Definition loc_65 : location_info := LocationInfo file_1 273 18 273 22.
  Definition loc_66 : location_info := LocationInfo file_1 273 18 273 22.

  (* Definition of struct [__cerbty_unnamed_tag_486]. *)
  Program Definition struct___cerbty_unnamed_tag_486 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [atomic_flag]. *)
  Program Definition struct_atomic_flag := {|
    sl_members := [
      (Some "_Value", bool_layout)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [spinlock]. *)
  Program Definition struct_spinlock := {|
    sl_members := [
      (Some "lock", bool_layout)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [chunk]. *)
  Program Definition struct_chunk := {|
    sl_members := [
      (Some "size", it_layout size_t);
      (Some "next", void*)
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

  (* Definition of function [free]. *)
  Definition impl_free : function := {|
    f_args := [
      ("list", void*);
      ("data", void*);
      ("sz", it_layout size_t)
    ];
    f_local_vars := [
      ("cur", void*);
      ("entry", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "cur" <-{ PtrOp }
          LocInfoE loc_65 (use{PtrOp} (LocInfoE loc_66 ("list"))) ;
        locinfo: loc_12 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_59 ;
        if{IntOp i32, None}: LocInfoE loc_59 ((LocInfoE loc_60 (use{PtrOp} (LocInfoE loc_62 (!{PtrOp} (LocInfoE loc_63 ("cur")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_64 (NULL)))
        then
        locinfo: loc_50 ;
          Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_50 ;
        if{IntOp i32, Some "#4"}: LocInfoE loc_50 ((LocInfoE loc_51 (use{IntOp size_t} (LocInfoE loc_52 ("sz")))) ≤{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_53 (use{IntOp size_t} (LocInfoE loc_54 ((LocInfoE loc_55 (!{PtrOp} (LocInfoE loc_57 (!{PtrOp} (LocInfoE loc_58 ("cur")))))) at{struct_chunk} "size")))))
        then
        Goto "#5"
        else
        locinfo: loc_40 ;
          Goto "#6"
      ]> $
      <[ "#3" :=
        "entry" <-{ PtrOp }
          LocInfoE loc_34 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_34 (use{PtrOp} (LocInfoE loc_35 ("data"))))) ;
        locinfo: loc_14 ;
        LocInfoE loc_29 ((LocInfoE loc_30 (!{PtrOp} (LocInfoE loc_31 ("entry")))) at{struct_chunk} "size") <-{ IntOp size_t }
          LocInfoE loc_32 (use{IntOp size_t} (LocInfoE loc_33 ("sz"))) ;
        locinfo: loc_15 ;
        LocInfoE loc_22 ((LocInfoE loc_23 (!{PtrOp} (LocInfoE loc_24 ("entry")))) at{struct_chunk} "next") <-{ PtrOp }
          LocInfoE loc_25 (use{PtrOp} (LocInfoE loc_27 (!{PtrOp} (LocInfoE loc_28 ("cur"))))) ;
        locinfo: loc_16 ;
        LocInfoE loc_18 (!{PtrOp} (LocInfoE loc_19 ("cur"))) <-{ PtrOp }
          LocInfoE loc_20 (use{PtrOp} (LocInfoE loc_21 ("entry"))) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        locinfo: loc_40 ;
        LocInfoE loc_41 ("cur") <-{ PtrOp }
          LocInfoE loc_42 (&(LocInfoE loc_43 ((LocInfoE loc_44 (!{PtrOp} (LocInfoE loc_46 (!{PtrOp} (LocInfoE loc_47 ("cur")))))) at{struct_chunk} "next"))) ;
        locinfo: loc_12 ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        Goto "#3"
      ]> $
      <[ "#6" :=
        locinfo: loc_40 ;
        Goto "#4"
      ]> $∅
    )%E
  |}.
End code.
