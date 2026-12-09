From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [tutorial/t06_struct.c]. *)
Section code.
  Definition file_0 : string := "tutorial/t06_struct.c".
  Definition loc_2 : location_info := LocationInfo file_0 70 2 70 50.
  Definition loc_3 : location_info := LocationInfo file_0 70 9 70 49.
  Definition loc_4 : location_info := LocationInfo file_0 70 9 70 49.
  Definition loc_6 : location_info := LocationInfo file_0 70 30 70 31.
  Definition loc_7 : location_info := LocationInfo file_0 70 30 70 31.
  Definition loc_8 : location_info := LocationInfo file_0 70 38 70 39.
  Definition loc_9 : location_info := LocationInfo file_0 70 38 70 39.
  Definition loc_10 : location_info := LocationInfo file_0 70 46 70 47.
  Definition loc_11 : location_info := LocationInfo file_0 70 46 70 47.
  Definition loc_14 : location_info := LocationInfo file_0 77 2 77 30.
  Definition loc_15 : location_info := LocationInfo file_0 78 2 78 11.
  Definition loc_16 : location_info := LocationInfo file_0 78 9 78 10.
  Definition loc_17 : location_info := LocationInfo file_0 78 9 78 10.
  Definition loc_19 : location_info := LocationInfo file_0 77 26 77 27.
  Definition loc_20 : location_info := LocationInfo file_0 77 26 77 27.
  Definition loc_27 : location_info := LocationInfo file_0 85 2 85 35.
  Definition loc_28 : location_info := LocationInfo file_0 85 9 85 34.
  Definition loc_29 : location_info := LocationInfo file_0 85 9 85 34.
  Definition loc_32 : location_info := LocationInfo file_0 85 31 85 32.
  Definition loc_33 : location_info := LocationInfo file_0 85 31 85 32.
  Definition loc_37 : location_info := LocationInfo file_0 92 2 92 17.
  Definition loc_38 : location_info := LocationInfo file_0 93 2 93 31.
  Definition loc_39 : location_info := LocationInfo file_0 94 2 94 11.
  Definition loc_40 : location_info := LocationInfo file_0 94 9 94 10.
  Definition loc_41 : location_info := LocationInfo file_0 94 9 94 10.
  Definition loc_42 : location_info := LocationInfo file_0 93 2 93 3.
  Definition loc_43 : location_info := LocationInfo file_0 93 6 93 30.
  Definition loc_44 : location_info := LocationInfo file_0 93 6 93 30.
  Definition loc_48 : location_info := LocationInfo file_0 93 27 93 28.
  Definition loc_49 : location_info := LocationInfo file_0 93 27 93 28.
  Definition loc_52 : location_info := LocationInfo file_0 101 2 101 13.
  Definition loc_53 : location_info := LocationInfo file_0 101 9 101 12.
  Definition loc_54 : location_info := LocationInfo file_0 101 9 101 12.
  Definition loc_55 : location_info := LocationInfo file_0 101 9 101 10.
  Definition loc_58 : location_info := LocationInfo file_0 108 2 108 13.
  Definition loc_59 : location_info := LocationInfo file_0 108 2 108 8.
  Definition loc_60 : location_info := LocationInfo file_0 108 2 108 6.
  Definition loc_61 : location_info := LocationInfo file_0 108 4 108 5.
  Definition loc_62 : location_info := LocationInfo file_0 108 4 108 5.
  Definition loc_63 : location_info := LocationInfo file_0 108 11 108 12.
  Definition loc_64 : location_info := LocationInfo file_0 108 11 108 12.
  Definition loc_67 : location_info := LocationInfo file_0 115 2 115 13.
  Definition loc_68 : location_info := LocationInfo file_0 115 2 115 8.
  Definition loc_69 : location_info := LocationInfo file_0 115 2 115 6.
  Definition loc_70 : location_info := LocationInfo file_0 115 4 115 5.
  Definition loc_71 : location_info := LocationInfo file_0 115 4 115 5.
  Definition loc_72 : location_info := LocationInfo file_0 115 11 115 12.
  Definition loc_73 : location_info := LocationInfo file_0 115 11 115 12.
  Definition loc_76 : location_info := LocationInfo file_0 122 2 122 13.
  Definition loc_77 : location_info := LocationInfo file_0 122 2 122 8.
  Definition loc_78 : location_info := LocationInfo file_0 122 2 122 6.
  Definition loc_79 : location_info := LocationInfo file_0 122 4 122 5.
  Definition loc_80 : location_info := LocationInfo file_0 122 4 122 5.
  Definition loc_81 : location_info := LocationInfo file_0 122 11 122 12.
  Definition loc_82 : location_info := LocationInfo file_0 122 11 122 12.
  Definition loc_85 : location_info := LocationInfo file_0 127 2 127 41.
  Definition loc_86 : location_info := LocationInfo file_0 127 9 127 39.
  Definition loc_87 : location_info := LocationInfo file_0 127 9 127 25.
  Definition loc_88 : location_info := LocationInfo file_0 127 9 127 16.
  Definition loc_89 : location_info := LocationInfo file_0 127 9 127 16.
  Definition loc_90 : location_info := LocationInfo file_0 127 17 127 24.
  Definition loc_91 : location_info := LocationInfo file_0 127 17 127 21.
  Definition loc_92 : location_info := LocationInfo file_0 127 17 127 21.
  Definition loc_93 : location_info := LocationInfo file_0 127 22 127 23.
  Definition loc_94 : location_info := LocationInfo file_0 127 29 127 39.
  Definition loc_95 : location_info := LocationInfo file_0 127 38 127 39.

  (* Definition of struct [color]. *)
  Program Definition struct_color := {|
    sl_members := [
      (Some "r", it_layout u8);
      (Some "g", it_layout u8);
      (Some "b", it_layout u8)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of function [rgb]. *)
  Definition impl_rgb : function := {|
    f_args := [
      ("r", it_layout u8);
      ("g", it_layout u8);
      ("b", it_layout u8)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (StructInit struct_color [
                  ("r", LocInfoE loc_6 (use{IntOp u8} (LocInfoE loc_7 ("r"))) : expr) ;
                  ("g", LocInfoE loc_8 (use{IntOp u8} (LocInfoE loc_9 ("g"))) : expr) ;
                  ("b", LocInfoE loc_10 (use{IntOp u8} (LocInfoE loc_11 ("b"))) : expr)
                ])
      ]> $∅
    )%E
  |}.

  (* Definition of function [red]. *)
  Definition impl_red : function := {|
    f_args := [
      ("r", it_layout u8)
    ];
    f_local_vars := [
      ("c", layout_of struct_color)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "c" <-{ StructOp struct_color ([ IntOp u8 ; IntOp u8 ; IntOp u8 ]) }
          StructInit struct_color [
            ("r", LocInfoE loc_19 (use{IntOp u8} (LocInfoE loc_20 ("r"))) : expr) ;
            ("g", UnOp (CastOp $ IntOp u8) (IntOp i32) (i2v 0 i32) : expr) ;
            ("b", UnOp (CastOp $ IntOp u8) (IntOp i32) (i2v 0 i32) : expr)
          ] ;
        locinfo: loc_15 ;
        Return (LocInfoE loc_16 (use{StructOp struct_color ([ IntOp u8 ; IntOp u8 ; IntOp u8 ])} (LocInfoE loc_17 ("c"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [green]. *)
  Definition impl_green : function := {|
    f_args := [
      ("g", it_layout u8)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_27 ;
        Return (StructInit struct_color [
                  ("r", UnOp (CastOp $ IntOp u8) (IntOp i32) (i2v 0 i32) : expr) ;
                  ("g", LocInfoE loc_32 (use{IntOp u8} (LocInfoE loc_33 ("g"))) : expr) ;
                  ("b", UnOp (CastOp $ IntOp u8) (IntOp i32) (i2v 0 i32) : expr)
                ])
      ]> $∅
    )%E
  |}.

  (* Definition of function [blue]. *)
  Definition impl_blue : function := {|
    f_args := [
      ("b", it_layout u8)
    ];
    f_local_vars := [
      ("c", layout_of struct_color)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_38 ;
        LocInfoE loc_42 ("c") <-{ StructOp struct_color ([ IntOp u8 ; IntOp u8 ; IntOp u8 ]) }
          StructInit struct_color [
            ("r", UnOp (CastOp $ IntOp u8) (IntOp i32) (i2v 0 i32) : expr) ;
            ("g", UnOp (CastOp $ IntOp u8) (IntOp i32) (i2v 0 i32) : expr) ;
            ("b", LocInfoE loc_48 (use{IntOp u8} (LocInfoE loc_49 ("b"))) : expr)
          ] ;
        locinfo: loc_39 ;
        Return (LocInfoE loc_40 (use{StructOp struct_color ([ IntOp u8 ; IntOp u8 ; IntOp u8 ])} (LocInfoE loc_41 ("c"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [getblue]. *)
  Definition impl_getblue : function := {|
    f_args := [
      ("b", layout_of struct_color)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_52 ;
        Return (LocInfoE loc_53 (use{IntOp u8} (LocInfoE loc_54 ((LocInfoE loc_55 ("b")) at{struct_color} "b"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [set_red]. *)
  Definition impl_set_red : function := {|
    f_args := [
      ("c", void*);
      ("r", it_layout u8)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_58 ;
        LocInfoE loc_59 ((LocInfoE loc_61 (!{PtrOp} (LocInfoE loc_62 ("c")))) at{struct_color} "r") <-{ IntOp u8 }
          LocInfoE loc_63 (use{IntOp u8} (LocInfoE loc_64 ("r"))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [set_green]. *)
  Definition impl_set_green : function := {|
    f_args := [
      ("c", void*);
      ("g", it_layout u8)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_67 ;
        LocInfoE loc_68 ((LocInfoE loc_70 (!{PtrOp} (LocInfoE loc_71 ("c")))) at{struct_color} "g") <-{ IntOp u8 }
          LocInfoE loc_72 (use{IntOp u8} (LocInfoE loc_73 ("g"))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [set_blue]. *)
  Definition impl_set_blue : function := {|
    f_args := [
      ("c", void*);
      ("b", it_layout u8)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_76 ;
        LocInfoE loc_77 ((LocInfoE loc_79 (!{PtrOp} (LocInfoE loc_80 ("c")))) at{struct_color} "b") <-{ IntOp u8 }
          LocInfoE loc_81 (use{IntOp u8} (LocInfoE loc_82 ("b"))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [argtest]. *)
  Definition impl_argtest (global_blue global_getblue : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_85 ;
        assert{IntOp i32}: (LocInfoE loc_86 ((LocInfoE loc_87 (UnOp (CastOp $ IntOp i32) (IntOp u8) (LocInfoE loc_87 (Call (LocInfoE loc_89 (global_getblue)) [@{expr} LocInfoE loc_90 (Call (LocInfoE loc_92 (global_blue)) [@{expr} LocInfoE loc_93 (UnOp (CastOp $ IntOp u8) (IntOp i32) (LocInfoE loc_93 (i2v 5 i32))) ]) ])))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_94 (UnOp (CastOp $ IntOp i32) (IntOp u8) (LocInfoE loc_94 (UnOp (CastOp $ IntOp u8) (IntOp i32) (LocInfoE loc_95 (i2v 5 i32)))))))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
