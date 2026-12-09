From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [examples/spinlock.c]. *)
Section code.
  Definition file_0 : string := "examples/spinlock.c".
  Definition loc_2 : location_info := LocationInfo file_0 206 3 206 18.
  Definition loc_3 : location_info := LocationInfo file_0 206 3 206 13.
  Definition loc_4 : location_info := LocationInfo file_0 206 3 206 7.
  Definition loc_5 : location_info := LocationInfo file_0 206 3 206 7.
  Definition loc_6 : location_info := LocationInfo file_0 206 3 206 17.
  Definition loc_7 : location_info := LocationInfo file_0 206 16 206 17.
  Definition loc_10 : location_info := LocationInfo file_0 210 2 210 21.
  Definition loc_11 : location_info := LocationInfo file_0 212 2 214 3.
  Definition loc_12 : location_info := LocationInfo file_0 212 142 214 3.
  Definition loc_13 : location_info := LocationInfo file_0 213 4 213 17.
  Definition loc_14 : location_info := LocationInfo file_0 213 4 213 12.
  Definition loc_15 : location_info := LocationInfo file_0 213 15 213 16.
  Definition loc_16 : location_info := LocationInfo file_0 212 8 212 140.
  Definition loc_17 : location_info := LocationInfo file_0 212 8 212 128.
  Definition loc_18 : location_info := LocationInfo file_0 212 8 212 57.
  Definition loc_19 : location_info := LocationInfo file_0 212 58 212 69.
  Definition loc_20 : location_info := LocationInfo file_0 212 59 212 69.
  Definition loc_21 : location_info := LocationInfo file_0 212 59 212 63.
  Definition loc_22 : location_info := LocationInfo file_0 212 59 212 63.
  Definition loc_23 : location_info := LocationInfo file_0 212 71 212 80.
  Definition loc_24 : location_info := LocationInfo file_0 212 71 212 80.
  Definition loc_25 : location_info := LocationInfo file_0 212 72 212 80.
  Definition loc_26 : location_info := LocationInfo file_0 212 82 212 83.
  Definition loc_27 : location_info := LocationInfo file_0 212 82 212 83.
  Definition loc_28 : location_info := LocationInfo file_0 212 132 212 140.
  Definition loc_29 : location_info := LocationInfo file_0 212 139 212 140.
  Definition loc_30 : location_info := LocationInfo file_0 210 19 210 20.
  Definition loc_35 : location_info := LocationInfo file_0 219 2 219 72.
  Definition loc_36 : location_info := LocationInfo file_0 219 2 219 33.
  Definition loc_37 : location_info := LocationInfo file_0 219 34 219 45.
  Definition loc_38 : location_info := LocationInfo file_0 219 35 219 45.
  Definition loc_39 : location_info := LocationInfo file_0 219 35 219 39.
  Definition loc_40 : location_info := LocationInfo file_0 219 35 219 39.
  Definition loc_41 : location_info := LocationInfo file_0 219 47 219 48.
  Definition loc_44 : location_info := LocationInfo file_0 235 2 241 2.
  Definition loc_45 : location_info := LocationInfo file_0 235 37 238 2.
  Definition loc_46 : location_info := LocationInfo file_0 236 2 236 13.
  Definition loc_47 : location_info := LocationInfo file_0 237 2 237 13.
  Definition loc_48 : location_info := LocationInfo file_0 237 2 237 9.
  Definition loc_49 : location_info := LocationInfo file_0 237 2 237 9.
  Definition loc_50 : location_info := LocationInfo file_0 237 10 237 11.
  Definition loc_51 : location_info := LocationInfo file_0 237 10 237 11.
  Definition loc_52 : location_info := LocationInfo file_0 236 2 236 9.
  Definition loc_53 : location_info := LocationInfo file_0 236 2 236 9.
  Definition loc_54 : location_info := LocationInfo file_0 236 10 236 11.
  Definition loc_55 : location_info := LocationInfo file_0 236 10 236 11.
  Definition loc_56 : location_info := LocationInfo file_0 238 8 241 2.
  Definition loc_57 : location_info := LocationInfo file_0 239 2 239 13.
  Definition loc_58 : location_info := LocationInfo file_0 240 2 240 13.
  Definition loc_59 : location_info := LocationInfo file_0 240 2 240 9.
  Definition loc_60 : location_info := LocationInfo file_0 240 2 240 9.
  Definition loc_61 : location_info := LocationInfo file_0 240 10 240 11.
  Definition loc_62 : location_info := LocationInfo file_0 240 10 240 11.
  Definition loc_63 : location_info := LocationInfo file_0 239 2 239 9.
  Definition loc_64 : location_info := LocationInfo file_0 239 2 239 9.
  Definition loc_65 : location_info := LocationInfo file_0 239 10 239 11.
  Definition loc_66 : location_info := LocationInfo file_0 239 10 239 11.
  Definition loc_67 : location_info := LocationInfo file_0 235 6 235 35.
  Definition loc_68 : location_info := LocationInfo file_0 235 6 235 19.
  Definition loc_69 : location_info := LocationInfo file_0 235 18 235 19.
  Definition loc_70 : location_info := LocationInfo file_0 235 18 235 19.
  Definition loc_71 : location_info := LocationInfo file_0 235 22 235 35.
  Definition loc_72 : location_info := LocationInfo file_0 235 34 235 35.
  Definition loc_73 : location_info := LocationInfo file_0 235 34 235 35.
  Definition loc_76 : location_info := LocationInfo file_0 224 2 230 2.
  Definition loc_77 : location_info := LocationInfo file_0 224 13 227 2.
  Definition loc_78 : location_info := LocationInfo file_0 225 2 225 13.
  Definition loc_79 : location_info := LocationInfo file_0 226 2 226 13.
  Definition loc_80 : location_info := LocationInfo file_0 226 2 226 9.
  Definition loc_81 : location_info := LocationInfo file_0 226 2 226 9.
  Definition loc_82 : location_info := LocationInfo file_0 226 10 226 11.
  Definition loc_83 : location_info := LocationInfo file_0 226 10 226 11.
  Definition loc_84 : location_info := LocationInfo file_0 225 2 225 9.
  Definition loc_85 : location_info := LocationInfo file_0 225 2 225 9.
  Definition loc_86 : location_info := LocationInfo file_0 225 10 225 11.
  Definition loc_87 : location_info := LocationInfo file_0 225 10 225 11.
  Definition loc_88 : location_info := LocationInfo file_0 227 8 230 2.
  Definition loc_89 : location_info := LocationInfo file_0 228 2 228 13.
  Definition loc_90 : location_info := LocationInfo file_0 229 2 229 13.
  Definition loc_91 : location_info := LocationInfo file_0 229 2 229 9.
  Definition loc_92 : location_info := LocationInfo file_0 229 2 229 9.
  Definition loc_93 : location_info := LocationInfo file_0 229 10 229 11.
  Definition loc_94 : location_info := LocationInfo file_0 229 10 229 11.
  Definition loc_95 : location_info := LocationInfo file_0 228 2 228 9.
  Definition loc_96 : location_info := LocationInfo file_0 228 2 228 9.
  Definition loc_97 : location_info := LocationInfo file_0 228 10 228 11.
  Definition loc_98 : location_info := LocationInfo file_0 228 10 228 11.
  Definition loc_99 : location_info := LocationInfo file_0 224 6 224 11.
  Definition loc_100 : location_info := LocationInfo file_0 224 6 224 7.
  Definition loc_101 : location_info := LocationInfo file_0 224 6 224 7.
  Definition loc_102 : location_info := LocationInfo file_0 224 10 224 11.
  Definition loc_103 : location_info := LocationInfo file_0 224 10 224 11.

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

  (* Definition of function [sl_init]. *)
  Definition impl_sl_init : function := {|
    f_args := [
      ("lock", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        LocInfoE loc_3 ((LocInfoE loc_4 (!{PtrOp} (LocInfoE loc_5 ("lock")))) at{struct_spinlock} "lock") <-{ BoolOp, ScOrd }
          LocInfoE loc_7 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_7 (i2v 0 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [sl_lock]. *)
  Definition impl_sl_lock : function := {|
    f_args := [
      ("lock", void*)
    ];
    f_local_vars := [
      ("expected", bool_layout)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "expected" <-{ BoolOp }
          LocInfoE loc_30 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_30 (i2v 0 i32))) ;
        locinfo: loc_11 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_16 ;
        if{IntOp i32, None}: LocInfoE loc_16 ((LocInfoE loc_17 (UnOp (CastOp $ IntOp i32) (BoolOp) (LocInfoE loc_17 (CAS
                             (BoolOp)
                             (LocInfoE loc_19 (&(LocInfoE loc_20 ((LocInfoE loc_21 (!{PtrOp} (LocInfoE loc_22 ("lock")))) at{struct_spinlock} "lock"))))
                             (LocInfoE loc_23 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_24 (&(LocInfoE loc_25 ("expected"))))))
                             (LocInfoE loc_26 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_27 (i2v 1 i32)))))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_28 (UnOp (CastOp $ IntOp i32) (BoolOp) (LocInfoE loc_28 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_29 (i2v 0 i32)))))))
        then
        locinfo: loc_13 ;
          Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_13 ;
        LocInfoE loc_14 ("expected") <-{ BoolOp }
          LocInfoE loc_15 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_15 (i2v 0 i32))) ;
        locinfo: loc_11 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [sl_unlock]. *)
  Definition impl_sl_unlock : function := {|
    f_args := [
      ("lock", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_35 ;
        LocInfoE loc_38 ((LocInfoE loc_39 (!{PtrOp} (LocInfoE loc_40 ("lock")))) at{struct_spinlock} "lock") <-{ BoolOp, ScOrd }
          LocInfoE loc_41 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_41 (i2v 0 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [sl_lock_both]. *)
  Definition impl_sl_lock_both (global_sl_lock : loc): function := {|
    f_args := [
      ("a", void*);
      ("b", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_67 ;
        if{IntOp i32, None}: LocInfoE loc_67 ((LocInfoE loc_68 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_69 (use{PtrOp} (LocInfoE loc_70 ("a")))))) <{IntOp uintptr_t, IntOp uintptr_t, i32} (LocInfoE loc_71 (UnOp (CastOp $ IntOp uintptr_t) (PtrOp) (LocInfoE loc_72 (use{PtrOp} (LocInfoE loc_73 ("b")))))))
        then
        locinfo: loc_46 ;
          Goto "#1"
        else
        locinfo: loc_57 ;
          Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_46 ;
        expr: (LocInfoE loc_46 (Call (LocInfoE loc_53 (global_sl_lock)) [@{expr} LocInfoE loc_54 (use{PtrOp} (LocInfoE loc_55 ("a"))) ])) ;
        locinfo: loc_47 ;
        expr: (LocInfoE loc_47 (Call (LocInfoE loc_49 (global_sl_lock)) [@{expr} LocInfoE loc_50 (use{PtrOp} (LocInfoE loc_51 ("b"))) ])) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_57 ;
        expr: (LocInfoE loc_57 (Call (LocInfoE loc_64 (global_sl_lock)) [@{expr} LocInfoE loc_65 (use{PtrOp} (LocInfoE loc_66 ("b"))) ])) ;
        locinfo: loc_58 ;
        expr: (LocInfoE loc_58 (Call (LocInfoE loc_60 (global_sl_lock)) [@{expr} LocInfoE loc_61 (use{PtrOp} (LocInfoE loc_62 ("a"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [sl_lock_both_same_prov]. *)
  Definition impl_sl_lock_both_same_prov (global_sl_lock : loc): function := {|
    f_args := [
      ("a", void*);
      ("b", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_99 ;
        if{IntOp i32, None}: LocInfoE loc_99 ((LocInfoE loc_100 (use{PtrOp} (LocInfoE loc_101 ("a")))) <{PtrOp, PtrOp, i32} (LocInfoE loc_102 (use{PtrOp} (LocInfoE loc_103 ("b")))))
        then
        locinfo: loc_78 ;
          Goto "#1"
        else
        locinfo: loc_89 ;
          Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_78 ;
        expr: (LocInfoE loc_78 (Call (LocInfoE loc_85 (global_sl_lock)) [@{expr} LocInfoE loc_86 (use{PtrOp} (LocInfoE loc_87 ("a"))) ])) ;
        locinfo: loc_79 ;
        expr: (LocInfoE loc_79 (Call (LocInfoE loc_81 (global_sl_lock)) [@{expr} LocInfoE loc_82 (use{PtrOp} (LocInfoE loc_83 ("b"))) ])) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_89 ;
        expr: (LocInfoE loc_89 (Call (LocInfoE loc_96 (global_sl_lock)) [@{expr} LocInfoE loc_97 (use{PtrOp} (LocInfoE loc_98 ("b"))) ])) ;
        locinfo: loc_90 ;
        expr: (LocInfoE loc_90 (Call (LocInfoE loc_92 (global_sl_lock)) [@{expr} LocInfoE loc_93 (use{PtrOp} (LocInfoE loc_94 ("a"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
