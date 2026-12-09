From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [examples/shift.c]. *)
Section code.
  Definition file_0 : string := "examples/shift.c".
  Definition loc_2 : location_info := LocationInfo file_0 10 2 10 16.
  Definition loc_3 : location_info := LocationInfo file_0 10 9 10 15.
  Definition loc_4 : location_info := LocationInfo file_0 10 9 10 10.
  Definition loc_5 : location_info := LocationInfo file_0 10 9 10 10.
  Definition loc_6 : location_info := LocationInfo file_0 10 14 10 15.
  Definition loc_9 : location_info := LocationInfo file_0 18 2 18 16.
  Definition loc_10 : location_info := LocationInfo file_0 18 9 18 15.
  Definition loc_11 : location_info := LocationInfo file_0 18 9 18 10.
  Definition loc_12 : location_info := LocationInfo file_0 18 9 18 10.
  Definition loc_13 : location_info := LocationInfo file_0 18 14 18 15.

  (* Definition of function [times_two]. *)
  Definition impl_times_two : function := {|
    f_args := [
      ("x", it_layout u32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 ((LocInfoE loc_4 (use{IntOp u32} (LocInfoE loc_5 ("x")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_6 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_6 (i2v 1 i32))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [div_two]. *)
  Definition impl_div_two : function := {|
    f_args := [
      ("x", it_layout u32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_9 ;
        Return (LocInfoE loc_10 ((LocInfoE loc_11 (use{IntOp u32} (LocInfoE loc_12 ("x")))) >>{IntOp u32, IntOp u32} (LocInfoE loc_13 (UnOp (CastOp $ IntOp u32) (IntOp i32) (LocInfoE loc_13 (i2v 1 i32))))))
      ]> $∅
    )%E
  |}.
End code.
