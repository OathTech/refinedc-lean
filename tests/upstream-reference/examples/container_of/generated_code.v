From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [examples/container_of.c]. *)
Section code.
  Definition file_0 : string := "examples/container_of.c".
  Definition loc_2 : location_info := LocationInfo file_0 15 2 15 35.
  Definition loc_3 : location_info := LocationInfo file_0 16 2 16 16.
  Definition loc_4 : location_info := LocationInfo file_0 17 2 17 9.
  Definition loc_5 : location_info := LocationInfo file_0 18 2 18 86.
  Definition loc_6 : location_info := LocationInfo file_0 19 2 19 12.
  Definition loc_7 : location_info := LocationInfo file_0 20 2 20 13.
  Definition loc_8 : location_info := LocationInfo file_0 20 9 20 12.
  Definition loc_9 : location_info := LocationInfo file_0 20 9 20 12.
  Definition loc_10 : location_info := LocationInfo file_0 20 9 20 10.
  Definition loc_11 : location_info := LocationInfo file_0 19 2 19 7.
  Definition loc_12 : location_info := LocationInfo file_0 19 2 19 4.
  Definition loc_13 : location_info := LocationInfo file_0 19 2 19 4.
  Definition loc_14 : location_info := LocationInfo file_0 19 10 19 11.
  Definition loc_15 : location_info := LocationInfo file_0 18 20 18 85.
  Definition loc_16 : location_info := LocationInfo file_0 18 35 18 85.
  Definition loc_17 : location_info := LocationInfo file_0 18 37 18 57.
  Definition loc_18 : location_info := LocationInfo file_0 18 54 18 57.
  Definition loc_19 : location_info := LocationInfo file_0 18 54 18 57.
  Definition loc_20 : location_info := LocationInfo file_0 18 60 18 83.
  Definition loc_23 : location_info := LocationInfo file_0 17 2 17 4.
  Definition loc_24 : location_info := LocationInfo file_0 17 3 17 4.
  Definition loc_25 : location_info := LocationInfo file_0 17 3 17 4.
  Definition loc_26 : location_info := LocationInfo file_0 17 7 17 8.
  Definition loc_27 : location_info := LocationInfo file_0 16 11 16 15.
  Definition loc_28 : location_info := LocationInfo file_0 16 12 16 15.
  Definition loc_29 : location_info := LocationInfo file_0 16 12 16 13.
  Definition loc_33 : location_info := LocationInfo file_0 15 24 15 25.
  Definition loc_34 : location_info := LocationInfo file_0 15 32 15 33.

  (* Definition of struct [test]. *)
  Program Definition struct_test := {|
    sl_members := [
      (Some "a", it_layout i32);
      (Some "b", it_layout i32)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of function [container_of_test]. *)
  Definition impl_container_of_test : function := {|
    f_args := [
    ];
    f_local_vars := [
      ("b", void*);
      ("t", layout_of struct_test);
      ("pt", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "t" <-{ StructOp struct_test ([ IntOp i32 ; IntOp i32 ]) }
          StructInit struct_test [
            ("a", LocInfoE loc_33 (i2v 1 i32) : expr) ;
            ("b", LocInfoE loc_34 (i2v 2 i32) : expr)
          ] ;
        "b" <-{ PtrOp }
          LocInfoE loc_27 (&(LocInfoE loc_28 ((LocInfoE loc_29 ("t")) at{struct_test} "b"))) ;
        locinfo: loc_4 ;
        LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ("b"))) <-{ IntOp i32 }
          LocInfoE loc_26 (i2v 3 i32) ;
        "pt" <-{ PtrOp }
          LocInfoE loc_15 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_16 ((LocInfoE loc_17 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_18 (use{PtrOp} (LocInfoE loc_19 ("b")))))) at_neg_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_20 ((OffsetOf (struct_test) ("b"))))))) ;
        locinfo: loc_6 ;
        LocInfoE loc_11 ((LocInfoE loc_12 (!{PtrOp} (LocInfoE loc_13 ("pt")))) at{struct_test} "a") <-{ IntOp i32 }
          LocInfoE loc_14 (i2v 4 i32) ;
        locinfo: loc_7 ;
        Return (LocInfoE loc_8 (use{IntOp i32} (LocInfoE loc_9 ((LocInfoE loc_10 ("t")) at{struct_test} "a"))))
      ]> $∅
    )%E
  |}.
End code.
