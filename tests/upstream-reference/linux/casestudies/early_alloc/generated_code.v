From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [linux/casestudies/early_alloc.c]. *)
Section code.
  Definition file_0 : string := "linux/casestudies/early_alloc.c".
  Definition loc_2 : location_info := LocationInfo file_0 47 1 47 27.
  Definition loc_3 : location_info := LocationInfo file_0 47 8 47 26.
  Definition loc_4 : location_info := LocationInfo file_0 47 8 47 20.
  Definition loc_5 : location_info := LocationInfo file_0 47 9 47 12.
  Definition loc_6 : location_info := LocationInfo file_0 47 9 47 12.
  Definition loc_7 : location_info := LocationInfo file_0 47 15 47 19.
  Definition loc_8 : location_info := LocationInfo file_0 47 15 47 19.
  Definition loc_9 : location_info := LocationInfo file_0 47 24 47 26.
  Definition loc_12 : location_info := LocationInfo file_0 57 1 57 25.
  Definition loc_13 : location_info := LocationInfo file_0 58 1 58 13.
  Definition loc_14 : location_info := LocationInfo file_0 59 1 62 2.
  Definition loc_15 : location_info := LocationInfo file_0 63 1 63 24.
  Definition loc_16 : location_info := LocationInfo file_0 64 1 64 20.
  Definition loc_17 : location_info := LocationInfo file_0 64 8 64 19.
  Definition loc_18 : location_info := LocationInfo file_0 64 16 64 19.
  Definition loc_19 : location_info := LocationInfo file_0 64 16 64 19.
  Definition loc_20 : location_info := LocationInfo file_0 63 1 63 11.
  Definition loc_21 : location_info := LocationInfo file_0 63 1 63 11.
  Definition loc_22 : location_info := LocationInfo file_0 63 12 63 22.
  Definition loc_23 : location_info := LocationInfo file_0 63 19 63 22.
  Definition loc_24 : location_info := LocationInfo file_0 63 19 63 22.
  Definition loc_25 : location_info := LocationInfo file_0 59 16 62 2.
  Definition loc_26 : location_info := LocationInfo file_0 60 2 60 12.
  Definition loc_27 : location_info := LocationInfo file_0 61 2 61 24.
  Definition loc_28 : location_info := LocationInfo file_0 61 9 61 23.
  Definition loc_29 : location_info := LocationInfo file_0 60 2 60 5.
  Definition loc_30 : location_info := LocationInfo file_0 60 8 60 11.
  Definition loc_31 : location_info := LocationInfo file_0 60 8 60 11.
  Definition loc_32 : location_info := LocationInfo file_0 59 1 62 2.
  Definition loc_33 : location_info := LocationInfo file_0 59 5 59 14.
  Definition loc_34 : location_info := LocationInfo file_0 59 5 59 8.
  Definition loc_35 : location_info := LocationInfo file_0 59 5 59 8.
  Definition loc_36 : location_info := LocationInfo file_0 59 11 59 14.
  Definition loc_37 : location_info := LocationInfo file_0 59 11 59 14.
  Definition loc_38 : location_info := LocationInfo file_0 58 1 58 4.
  Definition loc_39 : location_info := LocationInfo file_0 58 1 58 13.
  Definition loc_40 : location_info := LocationInfo file_0 58 1 58 13.
  Definition loc_41 : location_info := LocationInfo file_0 58 1 58 4.
  Definition loc_42 : location_info := LocationInfo file_0 58 8 58 12.
  Definition loc_43 : location_info := LocationInfo file_0 57 21 57 24.
  Definition loc_44 : location_info := LocationInfo file_0 57 21 57 24.
  Definition loc_49 : location_info := LocationInfo file_0 69 1 69 13.
  Definition loc_50 : location_info := LocationInfo file_0 70 1 70 19.
  Definition loc_51 : location_info := LocationInfo file_0 71 1 71 12.
  Definition loc_52 : location_info := LocationInfo file_0 71 1 71 4.
  Definition loc_53 : location_info := LocationInfo file_0 71 7 71 11.
  Definition loc_54 : location_info := LocationInfo file_0 71 7 71 11.
  Definition loc_55 : location_info := LocationInfo file_0 70 1 70 4.
  Definition loc_56 : location_info := LocationInfo file_0 70 7 70 18.
  Definition loc_57 : location_info := LocationInfo file_0 70 7 70 11.
  Definition loc_58 : location_info := LocationInfo file_0 70 7 70 11.
  Definition loc_59 : location_info := LocationInfo file_0 70 14 70 18.
  Definition loc_60 : location_info := LocationInfo file_0 70 14 70 18.
  Definition loc_61 : location_info := LocationInfo file_0 69 1 69 5.
  Definition loc_62 : location_info := LocationInfo file_0 69 8 69 12.
  Definition loc_63 : location_info := LocationInfo file_0 69 8 69 12.
  Definition loc_66 : location_info := LocationInfo file_0 102 1 104 2.
  Definition loc_67 : location_info := LocationInfo file_0 106 1 106 27.
  Definition loc_68 : location_info := LocationInfo file_0 107 1 107 14.
  Definition loc_69 : location_info := LocationInfo file_0 108 1 108 15.
  Definition loc_70 : location_info := LocationInfo file_0 109 1 109 24.
  Definition loc_71 : location_info := LocationInfo file_0 110 1 110 20.
  Definition loc_72 : location_info := LocationInfo file_0 110 8 110 19.
  Definition loc_73 : location_info := LocationInfo file_0 110 16 110 19.
  Definition loc_74 : location_info := LocationInfo file_0 110 16 110 19.
  Definition loc_75 : location_info := LocationInfo file_0 109 1 109 11.
  Definition loc_76 : location_info := LocationInfo file_0 109 1 109 11.
  Definition loc_77 : location_info := LocationInfo file_0 109 12 109 22.
  Definition loc_78 : location_info := LocationInfo file_0 109 19 109 22.
  Definition loc_79 : location_info := LocationInfo file_0 109 19 109 22.
  Definition loc_80 : location_info := LocationInfo file_0 108 1 108 6.
  Definition loc_81 : location_info := LocationInfo file_0 108 1 108 15.
  Definition loc_82 : location_info := LocationInfo file_0 108 1 108 15.
  Definition loc_83 : location_info := LocationInfo file_0 108 1 108 6.
  Definition loc_84 : location_info := LocationInfo file_0 108 10 108 14.
  Definition loc_85 : location_info := LocationInfo file_0 107 1 107 5.
  Definition loc_86 : location_info := LocationInfo file_0 107 1 107 14.
  Definition loc_87 : location_info := LocationInfo file_0 107 1 107 14.
  Definition loc_88 : location_info := LocationInfo file_0 107 1 107 5.
  Definition loc_89 : location_info := LocationInfo file_0 107 9 107 13.
  Definition loc_90 : location_info := LocationInfo file_0 106 22 106 26.
  Definition loc_91 : location_info := LocationInfo file_0 106 22 106 26.
  Definition loc_94 : location_info := LocationInfo file_0 102 36 104 2.
  Definition loc_95 : location_info := LocationInfo file_0 103 2 103 24.
  Definition loc_96 : location_info := LocationInfo file_0 103 9 103 23.
  Definition loc_97 : location_info := LocationInfo file_0 102 1 104 2.
  Definition loc_98 : location_info := LocationInfo file_0 102 5 102 34.
  Definition loc_99 : location_info := LocationInfo file_0 102 5 102 10.
  Definition loc_100 : location_info := LocationInfo file_0 102 5 102 10.
  Definition loc_101 : location_info := LocationInfo file_0 102 14 102 34.
  Definition loc_102 : location_info := LocationInfo file_0 102 30 102 34.
  Definition loc_105 : location_info := LocationInfo file_0 124 1 124 14.
  Definition loc_106 : location_info := LocationInfo file_0 125 1 125 14.
  Definition loc_107 : location_info := LocationInfo file_0 126 1 126 13.
  Definition loc_108 : location_info := LocationInfo file_0 126 1 126 5.
  Definition loc_109 : location_info := LocationInfo file_0 126 8 126 12.
  Definition loc_110 : location_info := LocationInfo file_0 126 8 126 12.
  Definition loc_111 : location_info := LocationInfo file_0 125 1 125 6.
  Definition loc_112 : location_info := LocationInfo file_0 125 9 125 13.
  Definition loc_113 : location_info := LocationInfo file_0 125 9 125 13.
  Definition loc_114 : location_info := LocationInfo file_0 124 1 124 6.
  Definition loc_115 : location_info := LocationInfo file_0 124 9 124 13.
  Definition loc_116 : location_info := LocationInfo file_0 124 9 124 13.

  (* Definition of struct [__cerbty_unnamed_tag_486]. *)
  Program Definition struct___cerbty_unnamed_tag_486 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of function [hyp_early_alloc_nr_pages]. *)
  Definition impl_hyp_early_alloc_nr_pages (global_base global_cur : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 ((LocInfoE loc_4 ((LocInfoE loc_5 (use{IntOp u64} (LocInfoE loc_6 (global_cur)))) -{IntOp u64, IntOp u64} (LocInfoE loc_7 (use{IntOp u64} (LocInfoE loc_8 (global_base)))))) >>{IntOp u64, IntOp u64} (LocInfoE loc_9 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_9 (i2v 12 i32))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [hyp_early_alloc_page]. *)
  Definition impl_hyp_early_alloc_page (global_cur global_end global_clear_page : loc): function := {|
    f_args := [
      ("arg", void*)
    ];
    f_local_vars := [
      ("ret", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "ret" <-{ IntOp u64 }
          LocInfoE loc_43 (use{IntOp u64} (LocInfoE loc_44 (global_cur))) ;
        locinfo: loc_13 ;
        LocInfoE loc_38 (global_cur) <-{ IntOp u64 }
          LocInfoE loc_39 ((LocInfoE loc_40 (use{IntOp u64} (LocInfoE loc_41 (global_cur)))) +{IntOp u64, IntOp u64} (LocInfoE loc_42 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_42 (i2v 4096 i32))))) ;
        locinfo: loc_33 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_33 ((LocInfoE loc_34 (use{IntOp u64} (LocInfoE loc_35 (global_cur)))) >{IntOp u64, IntOp u64, i32} (LocInfoE loc_36 (use{IntOp u64} (LocInfoE loc_37 (global_end)))))
        then
        locinfo: loc_26 ;
          Goto "#2"
        else
        locinfo: loc_15 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_15 ;
        expr: (LocInfoE loc_15 (Call (LocInfoE loc_21 (global_clear_page)) [@{expr} LocInfoE loc_22 (UnOp (CastOp $ PtrOp) (IntOp u64) (LocInfoE loc_23 (use{IntOp u64} (LocInfoE loc_24 ("ret"))))) ])) ;
        locinfo: loc_16 ;
        Return (LocInfoE loc_17 (UnOp (CastOp $ PtrOp) (IntOp u64) (LocInfoE loc_18 (use{IntOp u64} (LocInfoE loc_19 ("ret"))))))
      ]> $
      <[ "#2" :=
        locinfo: loc_26 ;
        LocInfoE loc_29 (global_cur) <-{ IntOp u64 }
          LocInfoE loc_30 (use{IntOp u64} (LocInfoE loc_31 ("ret"))) ;
        locinfo: loc_27 ;
        Return (LocInfoE loc_28 (NULL))
      ]> $
      <[ "#3" :=
        locinfo: loc_15 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [hyp_early_alloc_init]. *)
  Definition impl_hyp_early_alloc_init (global_base global_cur global_end : loc): function := {|
    f_args := [
      ("virt", it_layout u64);
      ("size", it_layout u64)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_49 ;
        LocInfoE loc_61 (global_base) <-{ IntOp u64 }
          LocInfoE loc_62 (use{IntOp u64} (LocInfoE loc_63 ("virt"))) ;
        locinfo: loc_50 ;
        LocInfoE loc_55 (global_end) <-{ IntOp u64 }
          LocInfoE loc_56 ((LocInfoE loc_57 (use{IntOp u64} (LocInfoE loc_58 ("virt")))) +{IntOp u64, IntOp u64} (LocInfoE loc_59 (use{IntOp u64} (LocInfoE loc_60 ("size"))))) ;
        locinfo: loc_51 ;
        LocInfoE loc_52 (global_cur) <-{ IntOp u64 }
          LocInfoE loc_53 (use{IntOp u64} (LocInfoE loc_54 ("virt"))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [hyp_early_alloc_page1]. *)
  Definition impl_hyp_early_alloc_page1 (global_cur1 global_size1 global_clear_page : loc): function := {|
    f_args := [
      ("arg", void*)
    ];
    f_local_vars := [
      ("ret", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_98 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_98 ((LocInfoE loc_99 (use{IntOp u64} (LocInfoE loc_100 (global_size1)))) ≤{IntOp u64, IntOp u64, i32} (LocInfoE loc_101 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_102 (i2v 4096 i32)))))
        then
        locinfo: loc_95 ;
          Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        "ret" <-{ PtrOp }
          LocInfoE loc_90 (use{PtrOp} (LocInfoE loc_91 (global_cur1))) ;
        locinfo: loc_68 ;
        LocInfoE loc_85 (global_cur1) <-{ PtrOp }
          LocInfoE loc_86 ((LocInfoE loc_87 (use{PtrOp} (LocInfoE loc_88 (global_cur1)))) at_offset{it_layout u8, PtrOp, IntOp i32} (LocInfoE loc_89 (i2v 4096 i32))) ;
        locinfo: loc_69 ;
        LocInfoE loc_80 (global_size1) <-{ IntOp u64 }
          LocInfoE loc_81 ((LocInfoE loc_82 (use{IntOp u64} (LocInfoE loc_83 (global_size1)))) -{IntOp u64, IntOp u64} (LocInfoE loc_84 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_84 (i2v 4096 i32))))) ;
        locinfo: loc_70 ;
        expr: (LocInfoE loc_70 (Call (LocInfoE loc_76 (global_clear_page)) [@{expr} LocInfoE loc_77 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_78 (use{PtrOp} (LocInfoE loc_79 ("ret"))))) ])) ;
        locinfo: loc_71 ;
        Return (LocInfoE loc_72 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_73 (use{PtrOp} (LocInfoE loc_74 ("ret"))))))
      ]> $
      <[ "#2" :=
        locinfo: loc_95 ;
        Return (LocInfoE loc_96 (NULL))
      ]> $
      <[ "#3" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [hyp_early_alloc_init1]. *)
  Definition impl_hyp_early_alloc_init1 (global_base1 global_cur1 global_size1 : loc): function := {|
    f_args := [
      ("virt", void*);
      ("size", it_layout u64)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_105 ;
        LocInfoE loc_114 (global_base1) <-{ PtrOp }
          LocInfoE loc_115 (use{PtrOp} (LocInfoE loc_116 ("virt"))) ;
        locinfo: loc_106 ;
        LocInfoE loc_111 (global_size1) <-{ IntOp u64 }
          LocInfoE loc_112 (use{IntOp u64} (LocInfoE loc_113 ("size"))) ;
        locinfo: loc_107 ;
        LocInfoE loc_108 (global_cur1) <-{ PtrOp }
          LocInfoE loc_109 (use{PtrOp} (LocInfoE loc_110 ("virt"))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
