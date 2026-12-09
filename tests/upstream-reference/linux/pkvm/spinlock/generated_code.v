From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [linux/pkvm/spinlock.c]. *)
Section code.
  Definition file_0 : string := "linux/pkvm/spinlock.c".
  Definition loc_2 : location_info := LocationInfo file_0 212 2 212 18.
  Definition loc_3 : location_info := LocationInfo file_0 213 2 213 17.
  Definition loc_4 : location_info := LocationInfo file_0 213 2 213 12.
  Definition loc_5 : location_info := LocationInfo file_0 213 2 213 6.
  Definition loc_6 : location_info := LocationInfo file_0 213 2 213 6.
  Definition loc_7 : location_info := LocationInfo file_0 213 2 213 16.
  Definition loc_8 : location_info := LocationInfo file_0 213 15 213 16.
  Definition loc_9 : location_info := LocationInfo file_0 212 2 212 13.
  Definition loc_10 : location_info := LocationInfo file_0 212 2 212 6.
  Definition loc_11 : location_info := LocationInfo file_0 212 2 212 6.
  Definition loc_12 : location_info := LocationInfo file_0 212 2 212 17.
  Definition loc_13 : location_info := LocationInfo file_0 212 16 212 17.
  Definition loc_16 : location_info := LocationInfo file_0 219 2 219 15.
  Definition loc_17 : location_info := LocationInfo file_0 220 2 220 19.
  Definition loc_18 : location_info := LocationInfo file_0 223 2 232 19.
  Definition loc_19 : location_info := LocationInfo file_0 235 2 235 32.
  Definition loc_20 : location_info := LocationInfo file_0 235 30 235 32.
  Definition loc_21 : location_info := LocationInfo file_0 235 8 235 29.
  Definition loc_22 : location_info := LocationInfo file_0 235 8 235 19.
  Definition loc_23 : location_info := LocationInfo file_0 235 8 235 19.
  Definition loc_24 : location_info := LocationInfo file_0 235 8 235 12.
  Definition loc_25 : location_info := LocationInfo file_0 235 8 235 12.
  Definition loc_26 : location_info := LocationInfo file_0 235 23 235 29.
  Definition loc_27 : location_info := LocationInfo file_0 235 23 235 29.
  Definition loc_29 : location_info := LocationInfo file_0 223 5 232 3.
  Definition loc_30 : location_info := LocationInfo file_0 225 4 227 45.
  Definition loc_31 : location_info := LocationInfo file_0 230 4 230 22.
  Definition loc_32 : location_info := LocationInfo file_0 231 4 231 135.
  Definition loc_33 : location_info := LocationInfo file_0 231 4 231 10.
  Definition loc_34 : location_info := LocationInfo file_0 231 13 231 134.
  Definition loc_35 : location_info := LocationInfo file_0 231 13 231 62.
  Definition loc_36 : location_info := LocationInfo file_0 231 63 231 74.
  Definition loc_37 : location_info := LocationInfo file_0 231 64 231 74.
  Definition loc_38 : location_info := LocationInfo file_0 231 64 231 68.
  Definition loc_39 : location_info := LocationInfo file_0 231 64 231 68.
  Definition loc_40 : location_info := LocationInfo file_0 231 76 231 83.
  Definition loc_41 : location_info := LocationInfo file_0 231 76 231 83.
  Definition loc_42 : location_info := LocationInfo file_0 231 77 231 83.
  Definition loc_43 : location_info := LocationInfo file_0 231 85 231 89.
  Definition loc_44 : location_info := LocationInfo file_0 231 85 231 89.
  Definition loc_45 : location_info := LocationInfo file_0 231 85 231 89.
  Definition loc_46 : location_info := LocationInfo file_0 230 4 230 8.
  Definition loc_47 : location_info := LocationInfo file_0 230 11 230 21.
  Definition loc_48 : location_info := LocationInfo file_0 230 11 230 17.
  Definition loc_49 : location_info := LocationInfo file_0 230 11 230 17.
  Definition loc_50 : location_info := LocationInfo file_0 230 20 230 21.
  Definition loc_52 : location_info := LocationInfo file_0 225 7 227 5.
  Definition loc_53 : location_info := LocationInfo file_0 226 6 226 26.
  Definition loc_54 : location_info := LocationInfo file_0 226 6 226 12.
  Definition loc_55 : location_info := LocationInfo file_0 226 15 226 25.
  Definition loc_56 : location_info := LocationInfo file_0 226 15 226 25.
  Definition loc_57 : location_info := LocationInfo file_0 226 15 226 19.
  Definition loc_58 : location_info := LocationInfo file_0 226 15 226 19.
  Definition loc_59 : location_info := LocationInfo file_0 227 12 227 43.
  Definition loc_60 : location_info := LocationInfo file_0 227 12 227 18.
  Definition loc_61 : location_info := LocationInfo file_0 227 12 227 18.
  Definition loc_62 : location_info := LocationInfo file_0 227 22 227 43.
  Definition loc_63 : location_info := LocationInfo file_0 232 10 232 17.
  Definition loc_65 : location_info := LocationInfo file_0 232 11 232 17.
  Definition loc_66 : location_info := LocationInfo file_0 232 11 232 17.
  Definition loc_69 : location_info := LocationInfo file_0 242 2 242 27.
  Definition loc_70 : location_info := LocationInfo file_0 245 2 254 3.
  Definition loc_71 : location_info := LocationInfo file_0 245 43 251 3.
  Definition loc_72 : location_info := LocationInfo file_0 247 4 247 20.
  Definition loc_73 : location_info := LocationInfo file_0 250 4 250 19.
  Definition loc_74 : location_info := LocationInfo file_0 250 4 250 14.
  Definition loc_75 : location_info := LocationInfo file_0 250 4 250 8.
  Definition loc_76 : location_info := LocationInfo file_0 250 4 250 8.
  Definition loc_77 : location_info := LocationInfo file_0 250 4 250 18.
  Definition loc_78 : location_info := LocationInfo file_0 250 17 250 18.
  Definition loc_79 : location_info := LocationInfo file_0 247 4 247 15.
  Definition loc_80 : location_info := LocationInfo file_0 247 4 247 8.
  Definition loc_81 : location_info := LocationInfo file_0 247 4 247 8.
  Definition loc_82 : location_info := LocationInfo file_0 247 4 247 19.
  Definition loc_83 : location_info := LocationInfo file_0 247 18 247 19.
  Definition loc_84 : location_info := LocationInfo file_0 251 9 254 3.
  Definition loc_85 : location_info := LocationInfo file_0 253 4 253 29.
  Definition loc_86 : location_info := LocationInfo file_0 253 4 253 15.
  Definition loc_87 : location_info := LocationInfo file_0 253 4 253 8.
  Definition loc_88 : location_info := LocationInfo file_0 253 4 253 8.
  Definition loc_89 : location_info := LocationInfo file_0 253 4 253 28.
  Definition loc_90 : location_info := LocationInfo file_0 253 18 253 28.
  Definition loc_91 : location_info := LocationInfo file_0 253 18 253 24.
  Definition loc_92 : location_info := LocationInfo file_0 253 18 253 24.
  Definition loc_93 : location_info := LocationInfo file_0 253 27 253 28.
  Definition loc_94 : location_info := LocationInfo file_0 245 5 245 42.
  Definition loc_95 : location_info := LocationInfo file_0 245 5 245 11.
  Definition loc_96 : location_info := LocationInfo file_0 245 5 245 11.
  Definition loc_97 : location_info := LocationInfo file_0 245 15 245 42.
  Definition loc_98 : location_info := LocationInfo file_0 245 17 245 36.
  Definition loc_99 : location_info := LocationInfo file_0 245 39 245 40.
  Definition loc_100 : location_info := LocationInfo file_0 242 15 242 26.
  Definition loc_101 : location_info := LocationInfo file_0 242 15 242 26.
  Definition loc_102 : location_info := LocationInfo file_0 242 15 242 19.
  Definition loc_103 : location_info := LocationInfo file_0 242 15 242 19.

  (* Definition of struct [__cerbty_unnamed_tag_514]. *)
  Program Definition struct___cerbty_unnamed_tag_514 := {|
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

  (* Definition of struct [hyp_spinlock]. *)
  Program Definition struct_hyp_spinlock := {|
    sl_members := [
      (Some "owner", it_layout u16);
      (Some "next", it_layout u16)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of function [hyp_spin_lock_init]. *)
  Definition impl_hyp_spin_lock_init : function := {|
    f_args := [
      ("lock", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        LocInfoE loc_9 ((LocInfoE loc_10 (!{PtrOp} (LocInfoE loc_11 ("lock")))) at{struct_hyp_spinlock} "owner") <-{ IntOp u16, ScOrd }
          LocInfoE loc_13 (UnOp (CastOp $ IntOp u16) (IntOp i32) (LocInfoE loc_13 (i2v 0 i32))) ;
        locinfo: loc_3 ;
        LocInfoE loc_4 ((LocInfoE loc_5 (!{PtrOp} (LocInfoE loc_6 ("lock")))) at{struct_hyp_spinlock} "next") <-{ IntOp u16, ScOrd }
          LocInfoE loc_8 (UnOp (CastOp $ IntOp u16) (IntOp i32) (LocInfoE loc_8 (i2v 0 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [hyp_spin_lock]. *)
  Definition impl_hyp_spin_lock : function := {|
    f_args := [
      ("lock", void*)
    ];
    f_local_vars := [
      ("got_it", bool_layout);
      ("ticket", it_layout u16);
      ("next", it_layout u16)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_18 ;
        Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_63 ;
        if{IntOp i32, None}: LocInfoE loc_63 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_65 (UnOp (CastOp $ IntOp i32) (BoolOp) (LocInfoE loc_65 (use{BoolOp} (LocInfoE loc_66 ("got_it")))))))
        then
        locinfo: loc_18 ;
          Goto "#2"
        else
        locinfo: loc_19 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_30 ;
        Goto "#8"
      ]> $
      <[ "#3" :=
        locinfo: loc_19 ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        locinfo: loc_21 ;
        if{IntOp i32, None}: LocInfoE loc_21 ((LocInfoE loc_22 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_22 (use{IntOp u16, ScOrd} (LocInfoE loc_23 ((LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ("lock")))) at{struct_hyp_spinlock} "owner")))))) !={IntOp i32, IntOp i32, i32} (LocInfoE loc_26 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_26 (use{IntOp u16} (LocInfoE loc_27 ("ticket")))))))
        then
        locinfo: loc_19 ;
          Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        locinfo: loc_19 ;
        Goto "#4"
      ]> $
      <[ "#6" :=
        Return (VOID)
      ]> $
      <[ "#7" :=
        locinfo: loc_59 ;
        if{IntOp i32, None}: LocInfoE loc_59 ((LocInfoE loc_60 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_60 (use{IntOp u16} (LocInfoE loc_61 ("ticket")))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_62 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_62 (i2v (max_int u16) u16)))))
        then
        locinfo: loc_30 ;
          Goto "#8"
        else
        locinfo: loc_31 ;
          Goto "#9"
      ]> $
      <[ "#8" :=
        locinfo: loc_53 ;
        LocInfoE loc_54 ("ticket") <-{ IntOp u16 }
          LocInfoE loc_55 (use{IntOp u16, ScOrd} (LocInfoE loc_56 ((LocInfoE loc_57 (!{PtrOp} (LocInfoE loc_58 ("lock")))) at{struct_hyp_spinlock} "next"))) ;
        Goto "#7"
      ]> $
      <[ "#9" :=
        locinfo: loc_31 ;
        LocInfoE loc_46 ("next") <-{ IntOp u16 }
          LocInfoE loc_47 (UnOp (CastOp $ IntOp u16) (IntOp i32) (LocInfoE loc_47 ((LocInfoE loc_48 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_48 (use{IntOp u16} (LocInfoE loc_49 ("ticket")))))) +{IntOp i32, IntOp i32} (LocInfoE loc_50 (i2v 1 i32))))) ;
        locinfo: loc_32 ;
        LocInfoE loc_33 ("got_it") <-{ BoolOp } LocInfoE loc_34 (CAS
          (IntOp u16)
          (LocInfoE loc_36 (&(LocInfoE loc_37 ((LocInfoE loc_38 (!{PtrOp} (LocInfoE loc_39 ("lock")))) at{struct_hyp_spinlock} "next"))))
          (LocInfoE loc_40 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_41 (&(LocInfoE loc_42 ("ticket"))))))
          (LocInfoE loc_43 (UnOp (CastOp $ IntOp u16) (IntOp u16) (LocInfoE loc_44 (use{IntOp u16} (LocInfoE loc_45 ("next"))))))) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [hyp_spin_unlock]. *)
  Definition impl_hyp_spin_unlock : function := {|
    f_args := [
      ("lock", void*)
    ];
    f_local_vars := [
      ("ticket", it_layout u16)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "ticket" <-{ IntOp u16 }
          LocInfoE loc_100 (use{IntOp u16, ScOrd} (LocInfoE loc_101 ((LocInfoE loc_102 (!{PtrOp} (LocInfoE loc_103 ("lock")))) at{struct_hyp_spinlock} "owner"))) ;
        locinfo: loc_94 ;
        if{IntOp i32, None}: LocInfoE loc_94 ((LocInfoE loc_95 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_95 (use{IntOp u16} (LocInfoE loc_96 ("ticket")))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_97 ((LocInfoE loc_98 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_98 (i2v (max_int u16) u16)))) -{IntOp i32, IntOp i32} (LocInfoE loc_99 (i2v 1 i32)))))
        then
        locinfo: loc_72 ;
          Goto "#1"
        else
        locinfo: loc_85 ;
          Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_72 ;
        LocInfoE loc_79 ((LocInfoE loc_80 (!{PtrOp} (LocInfoE loc_81 ("lock")))) at{struct_hyp_spinlock} "owner") <-{ IntOp u16, ScOrd }
          LocInfoE loc_83 (UnOp (CastOp $ IntOp u16) (IntOp i32) (LocInfoE loc_83 (i2v 0 i32))) ;
        locinfo: loc_73 ;
        LocInfoE loc_74 ((LocInfoE loc_75 (!{PtrOp} (LocInfoE loc_76 ("lock")))) at{struct_hyp_spinlock} "next") <-{ IntOp u16, ScOrd }
          LocInfoE loc_78 (UnOp (CastOp $ IntOp u16) (IntOp i32) (LocInfoE loc_78 (i2v 0 i32))) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_85 ;
        LocInfoE loc_86 ((LocInfoE loc_87 (!{PtrOp} (LocInfoE loc_88 ("lock")))) at{struct_hyp_spinlock} "owner") <-{ IntOp u16, ScOrd }
          LocInfoE loc_90 (UnOp (CastOp $ IntOp u16) (IntOp i32) (LocInfoE loc_90 ((LocInfoE loc_91 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_91 (use{IntOp u16} (LocInfoE loc_92 ("ticket")))))) +{IntOp i32, IntOp i32} (LocInfoE loc_93 (i2v 1 i32))))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
