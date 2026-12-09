From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [linux/casestudies/page_alloc_find_buddy.c]. *)
Section code.
  Definition file_0 : string := "linux/casestudies/page_alloc_find_buddy.c".
  Definition file_1 : string := "include/refinedc.h".
  Definition loc_2 : location_info := LocationInfo file_1 127 2 127 47.
  Definition loc_3 : location_info := LocationInfo file_1 127 9 127 46.
  Definition loc_4 : location_info := LocationInfo file_1 127 9 127 32.
  Definition loc_5 : location_info := LocationInfo file_1 127 33 127 37.
  Definition loc_6 : location_info := LocationInfo file_1 127 33 127 37.
  Definition loc_7 : location_info := LocationInfo file_1 127 39 127 45.
  Definition loc_8 : location_info := LocationInfo file_1 127 39 127 45.
  Definition loc_11 : location_info := LocationInfo file_0 178 1 178 62.
  Definition loc_12 : location_info := LocationInfo file_0 178 8 178 61.
  Definition loc_13 : location_info := LocationInfo file_0 178 17 178 60.
  Definition loc_14 : location_info := LocationInfo file_0 178 18 178 37.
  Definition loc_15 : location_info := LocationInfo file_0 178 31 178 37.
  Definition loc_16 : location_info := LocationInfo file_0 178 31 178 37.
  Definition loc_17 : location_info := LocationInfo file_0 178 40 178 59.
  Definition loc_18 : location_info := LocationInfo file_0 178 40 178 59.
  Definition loc_21 : location_info := LocationInfo file_0 183 1 183 52.
  Definition loc_22 : location_info := LocationInfo file_0 183 8 183 51.
  Definition loc_23 : location_info := LocationInfo file_0 183 9 183 28.
  Definition loc_24 : location_info := LocationInfo file_0 183 22 183 28.
  Definition loc_25 : location_info := LocationInfo file_0 183 22 183 28.
  Definition loc_26 : location_info := LocationInfo file_0 183 31 183 50.
  Definition loc_27 : location_info := LocationInfo file_0 183 31 183 50.
  Definition loc_30 : location_info := LocationInfo file_0 288 1 288 22.
  Definition loc_31 : location_info := LocationInfo file_0 288 22 292 30.
  Definition loc_32 : location_info := LocationInfo file_0 293 1 293 109.
  Definition loc_33 : location_info := LocationInfo file_0 295 1 295 25.
  Definition loc_34 : location_info := LocationInfo file_0 296 1 297 24.
  Definition loc_35 : location_info := LocationInfo file_0 299 1 299 62.
  Definition loc_36 : location_info := LocationInfo file_0 299 8 299 61.
  Definition loc_37 : location_info := LocationInfo file_0 299 9 299 43.
  Definition loc_38 : location_info := LocationInfo file_0 299 29 299 42.
  Definition loc_39 : location_info := LocationInfo file_0 299 29 299 42.
  Definition loc_40 : location_info := LocationInfo file_0 299 46 299 60.
  Definition loc_41 : location_info := LocationInfo file_0 299 47 299 53.
  Definition loc_42 : location_info := LocationInfo file_0 299 47 299 53.
  Definition loc_43 : location_info := LocationInfo file_0 299 57 299 59.
  Definition loc_44 : location_info := LocationInfo file_0 297 2 297 24.
  Definition loc_45 : location_info := LocationInfo file_0 297 9 297 23.
  Definition loc_46 : location_info := LocationInfo file_0 296 1 297 24.
  Definition loc_47 : location_info := LocationInfo file_0 296 5 296 56.
  Definition loc_48 : location_info := LocationInfo file_0 296 5 296 29.
  Definition loc_49 : location_info := LocationInfo file_0 296 5 296 9.
  Definition loc_50 : location_info := LocationInfo file_0 296 5 296 9.
  Definition loc_51 : location_info := LocationInfo file_0 296 12 296 29.
  Definition loc_52 : location_info := LocationInfo file_0 296 12 296 29.
  Definition loc_53 : location_info := LocationInfo file_0 296 12 296 16.
  Definition loc_54 : location_info := LocationInfo file_0 296 12 296 16.
  Definition loc_55 : location_info := LocationInfo file_0 296 33 296 56.
  Definition loc_56 : location_info := LocationInfo file_0 296 33 296 37.
  Definition loc_57 : location_info := LocationInfo file_0 296 33 296 37.
  Definition loc_58 : location_info := LocationInfo file_0 296 41 296 56.
  Definition loc_59 : location_info := LocationInfo file_0 296 41 296 56.
  Definition loc_60 : location_info := LocationInfo file_0 296 41 296 45.
  Definition loc_61 : location_info := LocationInfo file_0 296 41 296 45.
  Definition loc_62 : location_info := LocationInfo file_0 295 1 295 5.
  Definition loc_63 : location_info := LocationInfo file_0 295 1 295 25.
  Definition loc_64 : location_info := LocationInfo file_0 295 1 295 25.
  Definition loc_65 : location_info := LocationInfo file_0 295 1 295 5.
  Definition loc_66 : location_info := LocationInfo file_0 295 9 295 24.
  Definition loc_67 : location_info := LocationInfo file_0 295 10 295 14.
  Definition loc_68 : location_info := LocationInfo file_0 295 18 295 23.
  Definition loc_69 : location_info := LocationInfo file_0 295 18 295 23.
  Definition loc_70 : location_info := LocationInfo file_0 293 20 293 108.
  Definition loc_71 : location_info := LocationInfo file_0 293 34 293 107.
  Definition loc_72 : location_info := LocationInfo file_0 293 35 293 100.
  Definition loc_73 : location_info := LocationInfo file_0 293 38 293 60.
  Definition loc_74 : location_info := LocationInfo file_0 293 57 293 60.
  Definition loc_75 : location_info := LocationInfo file_0 293 57 293 60.
  Definition loc_76 : location_info := LocationInfo file_0 293 63 293 97.
  Definition loc_77 : location_info := LocationInfo file_0 293 83 293 96.
  Definition loc_78 : location_info := LocationInfo file_0 293 83 293 96.
  Definition loc_79 : location_info := LocationInfo file_0 293 104 293 106.
  Definition loc_82 : location_info := LocationInfo file_0 288 1 288 21.
  Definition loc_83 : location_info := LocationInfo file_0 288 2 288 21.
  Definition loc_84 : location_info := LocationInfo file_0 288 3 288 7.
  Definition loc_85 : location_info := LocationInfo file_0 288 3 288 7.

  (* Definition of struct [__cerbty_unnamed_tag_486]. *)
  Program Definition struct___cerbty_unnamed_tag_486 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [hyp_page]. *)
  Program Definition struct_hyp_page := {|
    sl_members := [
      (Some "refcount", it_layout u16);
      (Some "order", it_layout u16)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [hyp_pool]. *)
  Program Definition struct_hyp_pool := {|
    sl_members := [
      (Some "range_start", it_layout u64);
      (Some "range_end", it_layout u64);
      (Some "max_order", it_layout u16);
      (None, Layout 6%nat 0%nat)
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

  (* Definition of function [hyp_phys_to_virt]. *)
  Definition impl_hyp_phys_to_virt (global_hyp_physvirt_offset : loc): function := {|
    f_args := [
      ("phys", it_layout u64)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (LocInfoE loc_12 (UnOp (CastOp $ PtrOp) (IntOp u64) (LocInfoE loc_13 ((LocInfoE loc_14 (UnOp (CastOp $ IntOp u64) (IntOp u64) (LocInfoE loc_15 (use{IntOp u64} (LocInfoE loc_16 ("phys")))))) -{IntOp u64, IntOp u64} (LocInfoE loc_17 (UnOp (CastOp $ IntOp u64) (IntOp i64) (LocInfoE loc_17 (use{IntOp i64} (LocInfoE loc_18 (global_hyp_physvirt_offset))))))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [hyp_virt_to_phys]. *)
  Definition impl_hyp_virt_to_phys (global_hyp_physvirt_offset : loc): function := {|
    f_args := [
      ("addr", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_21 ;
        Return (LocInfoE loc_22 ((LocInfoE loc_23 (UnOp (CastOp $ IntOp u64) (PtrOp) (LocInfoE loc_24 (use{PtrOp} (LocInfoE loc_25 ("addr")))))) +{IntOp u64, IntOp u64} (LocInfoE loc_26 (UnOp (CastOp $ IntOp u64) (IntOp i64) (LocInfoE loc_26 (use{IntOp i64} (LocInfoE loc_27 (global_hyp_physvirt_offset))))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [__find_buddy]. *)
  Definition impl___find_buddy (global___hyp_vmemmap : loc): function := {|
    f_args := [
      ("pool", void*);
      ("p", void*);
      ("order", it_layout u32)
    ];
    f_local_vars := [
      ("addr", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_30 ;
        expr: (LocInfoE loc_82 (&(LocInfoE loc_83 ((LocInfoE loc_84 (!{PtrOp} (LocInfoE loc_85 ("pool")))) at{struct_hyp_pool} "range_start")))) ;
        "addr" <-{ IntOp u64 }
          LocInfoE loc_70 (UnOp (CastOp $ IntOp u64) (IntOp ptrdiff_t) (LocInfoE loc_71 ((LocInfoE loc_72 ((LocInfoE loc_73 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_74 (use{PtrOp} (LocInfoE loc_75 ("p")))))) sub_ptr{layout_of struct_hyp_page, PtrOp, PtrOp} (LocInfoE loc_76 (UnOp (CastOp $ PtrOp) (IntOp u64) (LocInfoE loc_77 (use{IntOp u64} (LocInfoE loc_78 (global___hyp_vmemmap)))))))) <<{IntOp ptrdiff_t, IntOp ptrdiff_t} (LocInfoE loc_79 (UnOp (CastOp $ IntOp ptrdiff_t) (IntOp i32) (LocInfoE loc_79 (i2v 12 i32))))))) ;
        locinfo: loc_33 ;
        LocInfoE loc_62 ("addr") <-{ IntOp u64 }
          LocInfoE loc_63 ((LocInfoE loc_64 (use{IntOp u64} (LocInfoE loc_65 ("addr")))) ^{IntOp u64, IntOp u64} (LocInfoE loc_66 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_66 ((LocInfoE loc_67 (i2v 4096 i32)) <<{IntOp i32, IntOp i32} (LocInfoE loc_68 (UnOp (CastOp $ IntOp i32) (IntOp u32) (LocInfoE loc_68 (use{IntOp u32} (LocInfoE loc_69 ("order"))))))))))) ;
        locinfo: loc_47 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_47 ((LocInfoE loc_48 ((LocInfoE loc_49 (use{IntOp u64} (LocInfoE loc_50 ("addr")))) <{IntOp u64, IntOp u64, i32} (LocInfoE loc_51 (use{IntOp u64} (LocInfoE loc_52 ((LocInfoE loc_53 (!{PtrOp} (LocInfoE loc_54 ("pool")))) at{struct_hyp_pool} "range_start")))))) ||{IntOp i32, IntOp i32, i32} (LocInfoE loc_55 ((LocInfoE loc_56 (use{IntOp u64} (LocInfoE loc_57 ("addr")))) ≥{IntOp u64, IntOp u64, i32} (LocInfoE loc_58 (use{IntOp u64} (LocInfoE loc_59 ((LocInfoE loc_60 (!{PtrOp} (LocInfoE loc_61 ("pool")))) at{struct_hyp_pool} "range_end")))))))
        then
        locinfo: loc_44 ;
          Goto "#2"
        else
        locinfo: loc_35 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_35 ;
        Return (LocInfoE loc_36 ((LocInfoE loc_37 (UnOp (CastOp $ PtrOp) (IntOp u64) (LocInfoE loc_38 (use{IntOp u64} (LocInfoE loc_39 (global___hyp_vmemmap)))))) at_offset{layout_of struct_hyp_page, PtrOp, IntOp u64} (LocInfoE loc_40 ((LocInfoE loc_41 (use{IntOp u64} (LocInfoE loc_42 ("addr")))) >>{IntOp u64, IntOp u64} (LocInfoE loc_43 (UnOp (CastOp $ IntOp u64) (IntOp i32) (LocInfoE loc_43 (i2v 12 i32))))))))
      ]> $
      <[ "#2" :=
        locinfo: loc_44 ;
        Return (LocInfoE loc_45 (NULL))
      ]> $
      <[ "#3" :=
        locinfo: loc_35 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.
End code.
