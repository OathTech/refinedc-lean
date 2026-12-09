From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
From refinedc.examples.wrapping_add Require Import wrapping_def.
Set Default Proof Using "Type".

(* Generated from [examples/wrapping_add.c]. *)
Section code.
  Definition file_0 : string := "include/refinedc.h".
  Definition file_1 : string := "examples/wrapping_add.c".
  Definition loc_2 : location_info := LocationInfo file_0 114 2 114 47.
  Definition loc_3 : location_info := LocationInfo file_0 114 9 114 46.
  Definition loc_4 : location_info := LocationInfo file_0 114 9 114 32.
  Definition loc_5 : location_info := LocationInfo file_0 114 33 114 37.
  Definition loc_6 : location_info := LocationInfo file_0 114 33 114 37.
  Definition loc_7 : location_info := LocationInfo file_0 114 39 114 45.
  Definition loc_8 : location_info := LocationInfo file_0 114 39 114 45.
  Definition loc_11 : location_info := LocationInfo file_1 134 2 134 144.
  Definition loc_12 : location_info := LocationInfo file_1 134 9 134 143.
  Definition loc_13 : location_info := LocationInfo file_1 134 95 134 102.
  Definition loc_14 : location_info := LocationInfo file_1 134 96 134 97.
  Definition loc_15 : location_info := LocationInfo file_1 134 96 134 97.
  Definition loc_16 : location_info := LocationInfo file_1 134 100 134 101.
  Definition loc_17 : location_info := LocationInfo file_1 134 100 134 101.
  Definition loc_18 : location_info := LocationInfo file_1 134 84 134 85.
  Definition loc_19 : location_info := LocationInfo file_1 134 84 134 85.
  Definition loc_20 : location_info := LocationInfo file_1 134 125 134 142.
  Definition loc_21 : location_info := LocationInfo file_1 134 126 134 129.
  Definition loc_22 : location_info := LocationInfo file_1 134 126 134 129.
  Definition loc_23 : location_info := LocationInfo file_1 134 132 134 141.
  Definition loc_24 : location_info := LocationInfo file_1 134 134 134 135.
  Definition loc_25 : location_info := LocationInfo file_1 134 134 134 135.
  Definition loc_26 : location_info := LocationInfo file_1 134 138 134 139.
  Definition loc_27 : location_info := LocationInfo file_1 134 138 134 139.

  (* Definition of struct [__cerbty_unnamed_tag_486]. *)
  Program Definition struct___cerbty_unnamed_tag_486 := {|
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

  (* Definition of function [wrapping_add]. *)
  Definition impl_wrapping_add : function := {|
    f_args := [
      ("a", it_layout size_t);
      ("b", it_layout size_t);
      ("c", it_layout size_t)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (LocInfoE loc_12 (CheckedMacroE (WrappingAdd size_t size_t) [
                                   (LocInfoE loc_18 (use{IntOp size_t} (LocInfoE loc_19 ("a"))) : expr) ;
                                   (LocInfoE loc_13 ((LocInfoE loc_14 (use{IntOp size_t} (LocInfoE loc_15 ("b")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_16 (use{IntOp size_t} (LocInfoE loc_17 ("c"))))) : expr)
                                 ] (LocInfoE loc_20 ((LocInfoE loc_21 (use{IntOp size_t} (LocInfoE loc_22 ("a")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_23 ((LocInfoE loc_24 (use{IntOp size_t} (LocInfoE loc_25 ("b")))) +{IntOp size_t, IntOp size_t} (LocInfoE loc_26 (use{IntOp size_t} (LocInfoE loc_27 ("c"))))))) : expr)))
      ]> $∅
    )%E
  |}.
End code.
