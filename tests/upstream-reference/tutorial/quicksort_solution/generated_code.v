From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [tutorial/quicksort_solution.c]. *)
Section code.
  Definition file_0 : string := "tutorial/quicksort_solution.c".
  Definition loc_2 : location_info := LocationInfo file_0 54 2 58 3.
  Definition loc_3 : location_info := LocationInfo file_0 54 27 56 3.
  Definition loc_4 : location_info := LocationInfo file_0 55 4 55 11.
  Definition loc_5 : location_info := LocationInfo file_0 55 4 55 6.
  Definition loc_6 : location_info := LocationInfo file_0 55 5 55 6.
  Definition loc_7 : location_info := LocationInfo file_0 55 5 55 6.
  Definition loc_8 : location_info := LocationInfo file_0 55 9 55 10.
  Definition loc_9 : location_info := LocationInfo file_0 55 9 55 10.
  Definition loc_10 : location_info := LocationInfo file_0 56 9 58 3.
  Definition loc_11 : location_info := LocationInfo file_0 57 4 57 27.
  Definition loc_12 : location_info := LocationInfo file_0 57 4 57 10.
  Definition loc_13 : location_info := LocationInfo file_0 57 4 57 10.
  Definition loc_14 : location_info := LocationInfo file_0 57 11 57 22.
  Definition loc_15 : location_info := LocationInfo file_0 57 12 57 22.
  Definition loc_16 : location_info := LocationInfo file_0 57 12 57 16.
  Definition loc_17 : location_info := LocationInfo file_0 57 12 57 16.
  Definition loc_18 : location_info := LocationInfo file_0 57 14 57 15.
  Definition loc_19 : location_info := LocationInfo file_0 57 14 57 15.
  Definition loc_20 : location_info := LocationInfo file_0 57 24 57 25.
  Definition loc_21 : location_info := LocationInfo file_0 57 24 57 25.
  Definition loc_22 : location_info := LocationInfo file_0 54 5 54 25.
  Definition loc_23 : location_info := LocationInfo file_0 54 5 54 7.
  Definition loc_24 : location_info := LocationInfo file_0 54 5 54 7.
  Definition loc_25 : location_info := LocationInfo file_0 54 6 54 7.
  Definition loc_26 : location_info := LocationInfo file_0 54 6 54 7.
  Definition loc_27 : location_info := LocationInfo file_0 54 11 54 25.
  Definition loc_30 : location_info := LocationInfo file_0 69 2 81 3.
  Definition loc_31 : location_info := LocationInfo file_0 69 27 71 3.
  Definition loc_32 : location_info := LocationInfo file_0 70 4 70 26.
  Definition loc_33 : location_info := LocationInfo file_0 70 11 70 25.
  Definition loc_34 : location_info := LocationInfo file_0 71 9 81 3.
  Definition loc_35 : location_info := LocationInfo file_0 72 4 72 48.
  Definition loc_36 : location_info := LocationInfo file_0 73 4 73 21.
  Definition loc_37 : location_info := LocationInfo file_0 74 4 80 5.
  Definition loc_38 : location_info := LocationInfo file_0 74 27 78 5.
  Definition loc_39 : location_info := LocationInfo file_0 75 6 75 22.
  Definition loc_40 : location_info := LocationInfo file_0 76 6 76 24.
  Definition loc_41 : location_info := LocationInfo file_0 77 6 77 18.
  Definition loc_42 : location_info := LocationInfo file_0 77 13 77 17.
  Definition loc_43 : location_info := LocationInfo file_0 77 13 77 17.
  Definition loc_44 : location_info := LocationInfo file_0 76 6 76 16.
  Definition loc_45 : location_info := LocationInfo file_0 76 6 76 10.
  Definition loc_46 : location_info := LocationInfo file_0 76 6 76 10.
  Definition loc_47 : location_info := LocationInfo file_0 76 19 76 23.
  Definition loc_48 : location_info := LocationInfo file_0 76 19 76 23.
  Definition loc_49 : location_info := LocationInfo file_0 75 6 75 8.
  Definition loc_50 : location_info := LocationInfo file_0 75 7 75 8.
  Definition loc_51 : location_info := LocationInfo file_0 75 7 75 8.
  Definition loc_52 : location_info := LocationInfo file_0 75 11 75 21.
  Definition loc_53 : location_info := LocationInfo file_0 75 11 75 21.
  Definition loc_54 : location_info := LocationInfo file_0 75 11 75 15.
  Definition loc_55 : location_info := LocationInfo file_0 75 11 75 15.
  Definition loc_56 : location_info := LocationInfo file_0 75 13 75 14.
  Definition loc_57 : location_info := LocationInfo file_0 75 13 75 14.
  Definition loc_58 : location_info := LocationInfo file_0 78 11 80 5.
  Definition loc_59 : location_info := LocationInfo file_0 79 6 79 18.
  Definition loc_60 : location_info := LocationInfo file_0 79 13 79 17.
  Definition loc_61 : location_info := LocationInfo file_0 79 13 79 17.
  Definition loc_62 : location_info := LocationInfo file_0 74 7 74 25.
  Definition loc_63 : location_info := LocationInfo file_0 74 7 74 12.
  Definition loc_64 : location_info := LocationInfo file_0 74 7 74 12.
  Definition loc_65 : location_info := LocationInfo file_0 74 16 74 25.
  Definition loc_66 : location_info := LocationInfo file_0 74 16 74 25.
  Definition loc_67 : location_info := LocationInfo file_0 74 16 74 20.
  Definition loc_68 : location_info := LocationInfo file_0 74 16 74 20.
  Definition loc_69 : location_info := LocationInfo file_0 74 18 74 19.
  Definition loc_70 : location_info := LocationInfo file_0 74 18 74 19.
  Definition loc_71 : location_info := LocationInfo file_0 73 18 73 20.
  Definition loc_72 : location_info := LocationInfo file_0 73 18 73 20.
  Definition loc_73 : location_info := LocationInfo file_0 73 19 73 20.
  Definition loc_74 : location_info := LocationInfo file_0 73 19 73 20.
  Definition loc_77 : location_info := LocationInfo file_0 72 18 72 47.
  Definition loc_78 : location_info := LocationInfo file_0 72 18 72 27.
  Definition loc_79 : location_info := LocationInfo file_0 72 18 72 27.
  Definition loc_80 : location_info := LocationInfo file_0 72 28 72 39.
  Definition loc_81 : location_info := LocationInfo file_0 72 29 72 39.
  Definition loc_82 : location_info := LocationInfo file_0 72 29 72 33.
  Definition loc_83 : location_info := LocationInfo file_0 72 29 72 33.
  Definition loc_84 : location_info := LocationInfo file_0 72 31 72 32.
  Definition loc_85 : location_info := LocationInfo file_0 72 31 72 32.
  Definition loc_86 : location_info := LocationInfo file_0 72 41 72 46.
  Definition loc_87 : location_info := LocationInfo file_0 72 41 72 46.
  Definition loc_90 : location_info := LocationInfo file_0 69 5 69 25.
  Definition loc_91 : location_info := LocationInfo file_0 69 5 69 7.
  Definition loc_92 : location_info := LocationInfo file_0 69 5 69 7.
  Definition loc_93 : location_info := LocationInfo file_0 69 6 69 7.
  Definition loc_94 : location_info := LocationInfo file_0 69 6 69 7.
  Definition loc_95 : location_info := LocationInfo file_0 69 11 69 25.
  Definition loc_98 : location_info := LocationInfo file_0 91 2 99 3.
  Definition loc_99 : location_info := LocationInfo file_0 91 27 93 3.
  Definition loc_100 : location_info := LocationInfo file_0 92 4 92 11.
  Definition loc_102 : location_info := LocationInfo file_0 93 9 99 3.
  Definition loc_103 : location_info := LocationInfo file_0 94 4 94 26.
  Definition loc_104 : location_info := LocationInfo file_0 95 4 95 40.
  Definition loc_105 : location_info := LocationInfo file_0 96 4 96 23.
  Definition loc_106 : location_info := LocationInfo file_0 97 4 97 17.
  Definition loc_107 : location_info := LocationInfo file_0 98 4 98 22.
  Definition loc_108 : location_info := LocationInfo file_0 98 4 98 10.
  Definition loc_109 : location_info := LocationInfo file_0 98 4 98 10.
  Definition loc_110 : location_info := LocationInfo file_0 98 11 98 12.
  Definition loc_111 : location_info := LocationInfo file_0 98 11 98 12.
  Definition loc_112 : location_info := LocationInfo file_0 98 14 98 20.
  Definition loc_113 : location_info := LocationInfo file_0 98 14 98 20.
  Definition loc_114 : location_info := LocationInfo file_0 97 4 97 13.
  Definition loc_115 : location_info := LocationInfo file_0 97 4 97 13.
  Definition loc_116 : location_info := LocationInfo file_0 97 14 97 15.
  Definition loc_117 : location_info := LocationInfo file_0 97 14 97 15.
  Definition loc_118 : location_info := LocationInfo file_0 96 4 96 13.
  Definition loc_119 : location_info := LocationInfo file_0 96 4 96 13.
  Definition loc_120 : location_info := LocationInfo file_0 96 14 96 21.
  Definition loc_121 : location_info := LocationInfo file_0 96 15 96 21.
  Definition loc_122 : location_info := LocationInfo file_0 95 20 95 39.
  Definition loc_123 : location_info := LocationInfo file_0 95 20 95 29.
  Definition loc_124 : location_info := LocationInfo file_0 95 20 95 29.
  Definition loc_125 : location_info := LocationInfo file_0 95 30 95 31.
  Definition loc_126 : location_info := LocationInfo file_0 95 30 95 31.
  Definition loc_127 : location_info := LocationInfo file_0 95 33 95 38.
  Definition loc_128 : location_info := LocationInfo file_0 95 33 95 38.
  Definition loc_131 : location_info := LocationInfo file_0 94 16 94 25.
  Definition loc_132 : location_info := LocationInfo file_0 94 16 94 25.
  Definition loc_133 : location_info := LocationInfo file_0 94 16 94 20.
  Definition loc_134 : location_info := LocationInfo file_0 94 16 94 20.
  Definition loc_135 : location_info := LocationInfo file_0 94 18 94 19.
  Definition loc_136 : location_info := LocationInfo file_0 94 18 94 19.
  Definition loc_139 : location_info := LocationInfo file_0 91 5 91 25.
  Definition loc_140 : location_info := LocationInfo file_0 91 5 91 7.
  Definition loc_141 : location_info := LocationInfo file_0 91 5 91 7.
  Definition loc_142 : location_info := LocationInfo file_0 91 6 91 7.
  Definition loc_143 : location_info := LocationInfo file_0 91 6 91 7.
  Definition loc_144 : location_info := LocationInfo file_0 91 11 91 25.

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
        locinfo: loc_22 ;
        if{IntOp i32, None}: LocInfoE loc_22 ((LocInfoE loc_23 (use{PtrOp} (LocInfoE loc_25 (!{PtrOp} (LocInfoE loc_26 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_27 (NULL)))
        then
        locinfo: loc_4 ;
          Goto "#1"
        else
        locinfo: loc_11 ;
          Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_4 ;
        LocInfoE loc_6 (!{PtrOp} (LocInfoE loc_7 ("l"))) <-{ PtrOp }
          LocInfoE loc_8 (use{PtrOp} (LocInfoE loc_9 ("k"))) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_11 ;
        expr: (LocInfoE loc_11 (Call (LocInfoE loc_13 (global_append)) [@{expr} LocInfoE loc_14 (&(LocInfoE loc_15 ((LocInfoE loc_16 (!{PtrOp} (LocInfoE loc_18 (!{PtrOp} (LocInfoE loc_19 ("l")))))) at{struct_list_node} "next"))) ;
        LocInfoE loc_20 (use{PtrOp} (LocInfoE loc_21 ("k"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [partition]. *)
  Definition impl_partition (global_partition : loc): function := {|
    f_args := [
      ("l", void*);
      ("pivot", it_layout i32)
    ];
    f_local_vars := [
      ("rest", void*);
      ("head", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_90 ;
        if{IntOp i32, None}: LocInfoE loc_90 ((LocInfoE loc_91 (use{PtrOp} (LocInfoE loc_93 (!{PtrOp} (LocInfoE loc_94 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_95 (NULL)))
        then
        locinfo: loc_32 ;
          Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_32 ;
        Return (LocInfoE loc_33 (NULL))
      ]> $
      <[ "#2" :=
        "rest" <-{ PtrOp }
          LocInfoE loc_77 (Call (LocInfoE loc_79 (global_partition)) [@{expr} LocInfoE loc_80 (&(LocInfoE loc_81 ((LocInfoE loc_82 (!{PtrOp} (LocInfoE loc_84 (!{PtrOp} (LocInfoE loc_85 ("l")))))) at{struct_list_node} "next"))) ;
          LocInfoE loc_86 (use{IntOp i32} (LocInfoE loc_87 ("pivot"))) ]) ;
        "head" <-{ PtrOp }
          LocInfoE loc_71 (use{PtrOp} (LocInfoE loc_73 (!{PtrOp} (LocInfoE loc_74 ("l"))))) ;
        locinfo: loc_62 ;
        if{IntOp i32, None}: LocInfoE loc_62 ((LocInfoE loc_63 (use{IntOp i32} (LocInfoE loc_64 ("pivot")))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_65 (use{IntOp i32} (LocInfoE loc_66 ((LocInfoE loc_67 (!{PtrOp} (LocInfoE loc_69 (!{PtrOp} (LocInfoE loc_70 ("l")))))) at{struct_list_node} "val")))))
        then
        locinfo: loc_39 ;
          Goto "#3"
        else
        locinfo: loc_59 ;
          Goto "#4"
      ]> $
      <[ "#3" :=
        locinfo: loc_39 ;
        LocInfoE loc_50 (!{PtrOp} (LocInfoE loc_51 ("l"))) <-{ PtrOp }
          LocInfoE loc_52 (use{PtrOp} (LocInfoE loc_53 ((LocInfoE loc_54 (!{PtrOp} (LocInfoE loc_56 (!{PtrOp} (LocInfoE loc_57 ("l")))))) at{struct_list_node} "next"))) ;
        locinfo: loc_40 ;
        LocInfoE loc_44 ((LocInfoE loc_45 (!{PtrOp} (LocInfoE loc_46 ("head")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_47 (use{PtrOp} (LocInfoE loc_48 ("rest"))) ;
        locinfo: loc_41 ;
        Return (LocInfoE loc_42 (use{PtrOp} (LocInfoE loc_43 ("head"))))
      ]> $
      <[ "#4" :=
        locinfo: loc_59 ;
        Return (LocInfoE loc_60 (use{PtrOp} (LocInfoE loc_61 ("rest"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [quicksort]. *)
  Definition impl_quicksort (global_append global_partition global_quicksort : loc): function := {|
    f_args := [
      ("l", void*)
    ];
    f_local_vars := [
      ("pivot", it_layout i32);
      ("higher", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_139 ;
        if{IntOp i32, None}: LocInfoE loc_139 ((LocInfoE loc_140 (use{PtrOp} (LocInfoE loc_142 (!{PtrOp} (LocInfoE loc_143 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_144 (NULL)))
        then
        locinfo: loc_100 ;
          Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_100 ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        "pivot" <-{ IntOp i32 }
          LocInfoE loc_131 (use{IntOp i32} (LocInfoE loc_132 ((LocInfoE loc_133 (!{PtrOp} (LocInfoE loc_135 (!{PtrOp} (LocInfoE loc_136 ("l")))))) at{struct_list_node} "val"))) ;
        "higher" <-{ PtrOp }
          LocInfoE loc_122 (Call (LocInfoE loc_124 (global_partition)) [@{expr} LocInfoE loc_125 (use{PtrOp} (LocInfoE loc_126 ("l"))) ;
          LocInfoE loc_127 (use{IntOp i32} (LocInfoE loc_128 ("pivot"))) ]) ;
        locinfo: loc_105 ;
        expr: (LocInfoE loc_105 (Call (LocInfoE loc_119 (global_quicksort)) [@{expr} LocInfoE loc_120 (&(LocInfoE loc_121 ("higher"))) ])) ;
        locinfo: loc_106 ;
        expr: (LocInfoE loc_106 (Call (LocInfoE loc_115 (global_quicksort)) [@{expr} LocInfoE loc_116 (use{PtrOp} (LocInfoE loc_117 ("l"))) ])) ;
        locinfo: loc_107 ;
        expr: (LocInfoE loc_107 (Call (LocInfoE loc_109 (global_append)) [@{expr} LocInfoE loc_110 (use{PtrOp} (LocInfoE loc_111 ("l"))) ;
        LocInfoE loc_112 (use{PtrOp} (LocInfoE loc_113 ("higher"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
