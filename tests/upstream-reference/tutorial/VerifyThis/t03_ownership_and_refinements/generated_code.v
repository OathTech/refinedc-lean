From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [tutorial/VerifyThis/t03_ownership_and_refinements.c]. *)
Section code.
  Definition file_0 : string := "include/refinedc.h".
  Definition file_1 : string := "tutorial/VerifyThis/t03_ownership_and_refinements.c".
  Definition loc_2 : location_info := LocationInfo file_0 114 2 114 47.
  Definition loc_3 : location_info := LocationInfo file_0 114 9 114 46.
  Definition loc_4 : location_info := LocationInfo file_0 114 9 114 32.
  Definition loc_5 : location_info := LocationInfo file_0 114 33 114 37.
  Definition loc_6 : location_info := LocationInfo file_0 114 33 114 37.
  Definition loc_7 : location_info := LocationInfo file_0 114 39 114 45.
  Definition loc_8 : location_info := LocationInfo file_0 114 39 114 45.
  Definition loc_11 : location_info := LocationInfo file_1 176 2 180 3.
  Definition loc_12 : location_info := LocationInfo file_1 176 27 178 3.
  Definition loc_13 : location_info := LocationInfo file_1 177 4 177 11.
  Definition loc_14 : location_info := LocationInfo file_1 177 4 177 6.
  Definition loc_15 : location_info := LocationInfo file_1 177 5 177 6.
  Definition loc_16 : location_info := LocationInfo file_1 177 5 177 6.
  Definition loc_17 : location_info := LocationInfo file_1 177 9 177 10.
  Definition loc_18 : location_info := LocationInfo file_1 177 9 177 10.
  Definition loc_19 : location_info := LocationInfo file_1 178 9 180 3.
  Definition loc_20 : location_info := LocationInfo file_1 179 4 179 27.
  Definition loc_21 : location_info := LocationInfo file_1 179 4 179 10.
  Definition loc_22 : location_info := LocationInfo file_1 179 4 179 10.
  Definition loc_23 : location_info := LocationInfo file_1 179 11 179 22.
  Definition loc_24 : location_info := LocationInfo file_1 179 12 179 22.
  Definition loc_25 : location_info := LocationInfo file_1 179 12 179 16.
  Definition loc_26 : location_info := LocationInfo file_1 179 12 179 16.
  Definition loc_27 : location_info := LocationInfo file_1 179 14 179 15.
  Definition loc_28 : location_info := LocationInfo file_1 179 14 179 15.
  Definition loc_29 : location_info := LocationInfo file_1 179 24 179 25.
  Definition loc_30 : location_info := LocationInfo file_1 179 24 179 25.
  Definition loc_31 : location_info := LocationInfo file_1 176 5 176 25.
  Definition loc_32 : location_info := LocationInfo file_1 176 5 176 7.
  Definition loc_33 : location_info := LocationInfo file_1 176 5 176 7.
  Definition loc_34 : location_info := LocationInfo file_1 176 6 176 7.
  Definition loc_35 : location_info := LocationInfo file_1 176 6 176 7.
  Definition loc_36 : location_info := LocationInfo file_1 176 11 176 25.
  Definition loc_39 : location_info := LocationInfo file_1 185 2 185 62.
  Definition loc_40 : location_info := LocationInfo file_1 186 2 186 17.
  Definition loc_41 : location_info := LocationInfo file_1 186 18 186 47.
  Definition loc_42 : location_info := LocationInfo file_1 187 2 187 62.
  Definition loc_43 : location_info := LocationInfo file_1 188 2 188 17.
  Definition loc_44 : location_info := LocationInfo file_1 188 18 188 47.
  Definition loc_45 : location_info := LocationInfo file_1 189 2 189 24.
  Definition loc_46 : location_info := LocationInfo file_1 190 2 192 3.
  Definition loc_47 : location_info := LocationInfo file_1 190 30 192 3.
  Definition loc_48 : location_info := LocationInfo file_1 191 4 191 28.
  Definition loc_49 : location_info := LocationInfo file_1 191 11 191 26.
  Definition loc_50 : location_info := LocationInfo file_1 191 11 191 21.
  Definition loc_51 : location_info := LocationInfo file_1 191 11 191 21.
  Definition loc_52 : location_info := LocationInfo file_1 191 11 191 16.
  Definition loc_53 : location_info := LocationInfo file_1 191 11 191 16.
  Definition loc_54 : location_info := LocationInfo file_1 191 25 191 26.
  Definition loc_55 : location_info := LocationInfo file_1 190 2 192 3.
  Definition loc_56 : location_info := LocationInfo file_1 190 5 190 28.
  Definition loc_57 : location_info := LocationInfo file_1 190 5 190 10.
  Definition loc_58 : location_info := LocationInfo file_1 190 5 190 10.
  Definition loc_59 : location_info := LocationInfo file_1 190 14 190 28.
  Definition loc_60 : location_info := LocationInfo file_1 189 2 189 8.
  Definition loc_61 : location_info := LocationInfo file_1 189 2 189 8.
  Definition loc_62 : location_info := LocationInfo file_1 189 9 189 15.
  Definition loc_63 : location_info := LocationInfo file_1 189 10 189 15.
  Definition loc_64 : location_info := LocationInfo file_1 189 17 189 22.
  Definition loc_65 : location_info := LocationInfo file_1 189 17 189 22.
  Definition loc_66 : location_info := LocationInfo file_1 188 18 188 29.
  Definition loc_67 : location_info := LocationInfo file_1 188 18 188 23.
  Definition loc_68 : location_info := LocationInfo file_1 188 18 188 23.
  Definition loc_69 : location_info := LocationInfo file_1 188 32 188 46.
  Definition loc_70 : location_info := LocationInfo file_1 188 2 188 12.
  Definition loc_71 : location_info := LocationInfo file_1 188 2 188 7.
  Definition loc_72 : location_info := LocationInfo file_1 188 2 188 7.
  Definition loc_73 : location_info := LocationInfo file_1 188 15 188 16.
  Definition loc_74 : location_info := LocationInfo file_1 187 29 187 61.
  Definition loc_75 : location_info := LocationInfo file_1 187 29 187 35.
  Definition loc_76 : location_info := LocationInfo file_1 187 29 187 35.
  Definition loc_77 : location_info := LocationInfo file_1 187 36 187 60.
  Definition loc_80 : location_info := LocationInfo file_1 186 18 186 29.
  Definition loc_81 : location_info := LocationInfo file_1 186 18 186 23.
  Definition loc_82 : location_info := LocationInfo file_1 186 18 186 23.
  Definition loc_83 : location_info := LocationInfo file_1 186 32 186 46.
  Definition loc_84 : location_info := LocationInfo file_1 186 2 186 12.
  Definition loc_85 : location_info := LocationInfo file_1 186 2 186 7.
  Definition loc_86 : location_info := LocationInfo file_1 186 2 186 7.
  Definition loc_87 : location_info := LocationInfo file_1 186 15 186 16.
  Definition loc_88 : location_info := LocationInfo file_1 185 29 185 61.
  Definition loc_89 : location_info := LocationInfo file_1 185 29 185 35.
  Definition loc_90 : location_info := LocationInfo file_1 185 29 185 35.
  Definition loc_91 : location_info := LocationInfo file_1 185 36 185 60.

  (* Definition of struct [__cerbty_unnamed_tag_486]. *)
  Program Definition struct___cerbty_unnamed_tag_486 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [list_node]. *)
  Program Definition struct_list_node := {|
    sl_members := [
      (Some "val", it_layout i32);
      (None, Layout 4%nat 0%nat);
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

  (* Definition of function [append]. *)
  Definition impl_append (global_append : loc): function := {|
    f_args := [
      ("l", void*);
      ("k", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_31 ;
        if{IntOp i32, None}: LocInfoE loc_31 ((LocInfoE loc_32 (use{PtrOp} (LocInfoE loc_34 (!{PtrOp} (LocInfoE loc_35 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_36 (NULL)))
        then
        locinfo: loc_13 ;
          Goto "#1"
        else
        locinfo: loc_20 ;
          Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_13 ;
        LocInfoE loc_15 (!{PtrOp} (LocInfoE loc_16 ("l"))) <-{ PtrOp }
          LocInfoE loc_17 (use{PtrOp} (LocInfoE loc_18 ("k"))) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_20 ;
        expr: (LocInfoE loc_20 (Call (LocInfoE loc_22 (global_append)) [@{expr} LocInfoE loc_23 (&(LocInfoE loc_24 ((LocInfoE loc_25 (!{PtrOp} (LocInfoE loc_27 (!{PtrOp} (LocInfoE loc_28 ("l")))))) at{struct_list_node} "next"))) ;
        LocInfoE loc_29 (use{PtrOp} (LocInfoE loc_30 ("k"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [test]. *)
  Definition impl_test (global_append global_talloc : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
      ("node1", void*);
      ("node2", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "node1" <-{ PtrOp }
          LocInfoE loc_88 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_88 (Call (LocInfoE loc_90 (global_talloc)) [@{expr} LocInfoE loc_91 (i2v (layout_of struct_list_node).(ly_size) size_t) ]))) ;
        locinfo: loc_40 ;
        LocInfoE loc_84 ((LocInfoE loc_85 (!{PtrOp} (LocInfoE loc_86 ("node1")))) at{struct_list_node} "val") <-{ IntOp i32 }
          LocInfoE loc_87 (i2v 1 i32) ;
        locinfo: loc_41 ;
        LocInfoE loc_80 ((LocInfoE loc_81 (!{PtrOp} (LocInfoE loc_82 ("node1")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_83 (NULL) ;
        "node2" <-{ PtrOp }
          LocInfoE loc_74 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_74 (Call (LocInfoE loc_76 (global_talloc)) [@{expr} LocInfoE loc_77 (i2v (layout_of struct_list_node).(ly_size) size_t) ]))) ;
        locinfo: loc_43 ;
        LocInfoE loc_70 ((LocInfoE loc_71 (!{PtrOp} (LocInfoE loc_72 ("node2")))) at{struct_list_node} "val") <-{ IntOp i32 }
          LocInfoE loc_73 (i2v 2 i32) ;
        locinfo: loc_44 ;
        LocInfoE loc_66 ((LocInfoE loc_67 (!{PtrOp} (LocInfoE loc_68 ("node2")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_69 (NULL) ;
        locinfo: loc_45 ;
        expr: (LocInfoE loc_45 (Call (LocInfoE loc_61 (global_append)) [@{expr} LocInfoE loc_62 (&(LocInfoE loc_63 ("node1"))) ;
        LocInfoE loc_64 (use{PtrOp} (LocInfoE loc_65 ("node2"))) ])) ;
        locinfo: loc_56 ;
        if{IntOp i32, None}: LocInfoE loc_56 ((LocInfoE loc_57 (use{PtrOp} (LocInfoE loc_58 ("node1")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_59 (NULL)))
        then
        locinfo: loc_48 ;
          Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_48 ;
        assert{IntOp i32}: (LocInfoE loc_49 ((LocInfoE loc_50 (use{IntOp i32} (LocInfoE loc_51 ((LocInfoE loc_52 (!{PtrOp} (LocInfoE loc_53 ("node1")))) at{struct_list_node} "val")))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_54 (i2v 1 i32)))) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
