From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [examples/paper_example_2_1.c]. *)
Section code.
  Definition file_0 : string := "include/refinedc.h".
  Definition file_1 : string := "examples/paper_example_2_1.c".
  Definition loc_2 : location_info := LocationInfo file_0 118 2 118 47.
  Definition loc_3 : location_info := LocationInfo file_0 118 9 118 46.
  Definition loc_4 : location_info := LocationInfo file_0 118 9 118 32.
  Definition loc_5 : location_info := LocationInfo file_0 118 33 118 37.
  Definition loc_6 : location_info := LocationInfo file_0 118 33 118 37.
  Definition loc_7 : location_info := LocationInfo file_0 118 39 118 45.
  Definition loc_8 : location_info := LocationInfo file_0 118 39 118 45.
  Definition loc_11 : location_info := LocationInfo file_1 265 2 265 40.
  Definition loc_12 : location_info := LocationInfo file_1 266 2 266 15.
  Definition loc_13 : location_info := LocationInfo file_1 267 2 267 28.
  Definition loc_14 : location_info := LocationInfo file_1 267 9 267 27.
  Definition loc_15 : location_info := LocationInfo file_1 267 9 267 18.
  Definition loc_16 : location_info := LocationInfo file_1 267 9 267 18.
  Definition loc_17 : location_info := LocationInfo file_1 267 9 267 10.
  Definition loc_18 : location_info := LocationInfo file_1 267 9 267 10.
  Definition loc_19 : location_info := LocationInfo file_1 267 21 267 27.
  Definition loc_20 : location_info := LocationInfo file_1 267 21 267 27.
  Definition loc_21 : location_info := LocationInfo file_1 267 21 267 22.
  Definition loc_22 : location_info := LocationInfo file_1 267 21 267 22.
  Definition loc_23 : location_info := LocationInfo file_1 266 2 266 8.
  Definition loc_24 : location_info := LocationInfo file_1 266 2 266 3.
  Definition loc_25 : location_info := LocationInfo file_1 266 2 266 3.
  Definition loc_26 : location_info := LocationInfo file_1 266 2 266 15.
  Definition loc_27 : location_info := LocationInfo file_1 266 2 266 15.
  Definition loc_28 : location_info := LocationInfo file_1 266 2 266 8.
  Definition loc_29 : location_info := LocationInfo file_1 266 2 266 3.
  Definition loc_30 : location_info := LocationInfo file_1 266 2 266 3.
  Definition loc_31 : location_info := LocationInfo file_1 266 12 266 14.
  Definition loc_32 : location_info := LocationInfo file_1 266 12 266 14.
  Definition loc_33 : location_info := LocationInfo file_1 265 18 265 40.
  Definition loc_34 : location_info := LocationInfo file_1 265 25 265 39.
  Definition loc_35 : location_info := LocationInfo file_1 265 2 265 40.
  Definition loc_36 : location_info := LocationInfo file_1 265 5 265 16.
  Definition loc_37 : location_info := LocationInfo file_1 265 5 265 7.
  Definition loc_38 : location_info := LocationInfo file_1 265 5 265 7.
  Definition loc_39 : location_info := LocationInfo file_1 265 10 265 16.
  Definition loc_40 : location_info := LocationInfo file_1 265 10 265 16.
  Definition loc_41 : location_info := LocationInfo file_1 265 10 265 11.
  Definition loc_42 : location_info := LocationInfo file_1 265 10 265 11.
  Definition loc_45 : location_info := LocationInfo file_1 277 2 277 40.
  Definition loc_46 : location_info := LocationInfo file_1 278 2 278 15.
  Definition loc_47 : location_info := LocationInfo file_1 279 2 279 33.
  Definition loc_48 : location_info := LocationInfo file_1 280 2 280 18.
  Definition loc_49 : location_info := LocationInfo file_1 281 2 281 13.
  Definition loc_50 : location_info := LocationInfo file_1 281 9 281 12.
  Definition loc_51 : location_info := LocationInfo file_1 281 9 281 12.
  Definition loc_52 : location_info := LocationInfo file_1 280 2 280 11.
  Definition loc_53 : location_info := LocationInfo file_1 280 2 280 3.
  Definition loc_54 : location_info := LocationInfo file_1 280 2 280 3.
  Definition loc_55 : location_info := LocationInfo file_1 280 2 280 18.
  Definition loc_56 : location_info := LocationInfo file_1 280 2 280 18.
  Definition loc_57 : location_info := LocationInfo file_1 280 2 280 11.
  Definition loc_58 : location_info := LocationInfo file_1 280 2 280 3.
  Definition loc_59 : location_info := LocationInfo file_1 280 2 280 3.
  Definition loc_60 : location_info := LocationInfo file_1 280 15 280 17.
  Definition loc_61 : location_info := LocationInfo file_1 280 15 280 17.
  Definition loc_62 : location_info := LocationInfo file_1 279 23 279 32.
  Definition loc_63 : location_info := LocationInfo file_1 279 23 279 32.
  Definition loc_64 : location_info := LocationInfo file_1 279 23 279 24.
  Definition loc_65 : location_info := LocationInfo file_1 279 23 279 24.
  Definition loc_68 : location_info := LocationInfo file_1 278 2 278 8.
  Definition loc_69 : location_info := LocationInfo file_1 278 2 278 3.
  Definition loc_70 : location_info := LocationInfo file_1 278 2 278 3.
  Definition loc_71 : location_info := LocationInfo file_1 278 2 278 15.
  Definition loc_72 : location_info := LocationInfo file_1 278 2 278 15.
  Definition loc_73 : location_info := LocationInfo file_1 278 2 278 8.
  Definition loc_74 : location_info := LocationInfo file_1 278 2 278 3.
  Definition loc_75 : location_info := LocationInfo file_1 278 2 278 3.
  Definition loc_76 : location_info := LocationInfo file_1 278 12 278 14.
  Definition loc_77 : location_info := LocationInfo file_1 278 12 278 14.
  Definition loc_78 : location_info := LocationInfo file_1 277 18 277 40.
  Definition loc_79 : location_info := LocationInfo file_1 277 25 277 39.
  Definition loc_80 : location_info := LocationInfo file_1 277 2 277 40.
  Definition loc_81 : location_info := LocationInfo file_1 277 5 277 16.
  Definition loc_82 : location_info := LocationInfo file_1 277 5 277 7.
  Definition loc_83 : location_info := LocationInfo file_1 277 5 277 7.
  Definition loc_84 : location_info := LocationInfo file_1 277 10 277 16.
  Definition loc_85 : location_info := LocationInfo file_1 277 10 277 16.
  Definition loc_86 : location_info := LocationInfo file_1 277 10 277 11.
  Definition loc_87 : location_info := LocationInfo file_1 277 10 277 11.
  Definition loc_90 : location_info := LocationInfo file_1 299 2 299 17.
  Definition loc_91 : location_info := LocationInfo file_1 308 2 308 35.
  Definition loc_92 : location_info := LocationInfo file_1 308 35 312 18.
  Definition loc_93 : location_info := LocationInfo file_1 313 2 313 33.
  Definition loc_94 : location_info := LocationInfo file_1 314 2 314 19.
  Definition loc_95 : location_info := LocationInfo file_1 315 2 315 13.
  Definition loc_96 : location_info := LocationInfo file_1 315 9 315 12.
  Definition loc_97 : location_info := LocationInfo file_1 315 9 315 12.
  Definition loc_98 : location_info := LocationInfo file_1 314 2 314 11.
  Definition loc_99 : location_info := LocationInfo file_1 314 2 314 11.
  Definition loc_100 : location_info := LocationInfo file_1 314 12 314 17.
  Definition loc_101 : location_info := LocationInfo file_1 314 13 314 17.
  Definition loc_102 : location_info := LocationInfo file_1 313 14 313 32.
  Definition loc_103 : location_info := LocationInfo file_1 313 14 313 19.
  Definition loc_104 : location_info := LocationInfo file_1 313 14 313 19.
  Definition loc_105 : location_info := LocationInfo file_1 313 20 313 25.
  Definition loc_106 : location_info := LocationInfo file_1 313 21 313 25.
  Definition loc_107 : location_info := LocationInfo file_1 313 27 313 31.
  Definition loc_108 : location_info := LocationInfo file_1 313 27 313 31.
  Definition loc_111 : location_info := LocationInfo file_1 308 27 308 34.
  Definition loc_112 : location_info := LocationInfo file_1 308 28 308 34.
  Definition loc_113 : location_info := LocationInfo file_1 299 2 299 9.
  Definition loc_114 : location_info := LocationInfo file_1 299 2 299 9.
  Definition loc_115 : location_info := LocationInfo file_1 299 10 299 15.
  Definition loc_116 : location_info := LocationInfo file_1 299 11 299 15.
  Definition loc_119 : location_info := LocationInfo file_1 329 2 329 10.
  Definition loc_120 : location_info := LocationInfo file_1 329 2 329 4.
  Definition loc_121 : location_info := LocationInfo file_1 329 2 329 4.
  Definition loc_122 : location_info := LocationInfo file_1 329 2 329 4.
  Definition loc_123 : location_info := LocationInfo file_1 329 5 329 8.
  Definition loc_124 : location_info := LocationInfo file_1 329 5 329 8.
  Definition loc_127 : location_info := LocationInfo file_1 335 2 335 24.
  Definition loc_128 : location_info := LocationInfo file_1 336 2 336 30.
  Definition loc_129 : location_info := LocationInfo file_1 336 2 336 19.
  Definition loc_130 : location_info := LocationInfo file_1 336 2 336 19.
  Definition loc_131 : location_info := LocationInfo file_1 336 20 336 28.
  Definition loc_132 : location_info := LocationInfo file_1 336 20 336 28.
  Definition loc_133 : location_info := LocationInfo file_1 336 21 336 28.
  Definition loc_134 : location_info := LocationInfo file_1 336 21 336 28.
  Definition loc_135 : location_info := LocationInfo file_1 335 20 335 23.
  Definition loc_136 : location_info := LocationInfo file_1 335 20 335 23.
  Definition loc_141 : location_info := LocationInfo file_1 345 2 345 12.
  Definition loc_142 : location_info := LocationInfo file_1 346 2 346 47.
  Definition loc_143 : location_info := LocationInfo file_1 347 2 347 23.
  Definition loc_144 : location_info := LocationInfo file_1 347 2 347 19.
  Definition loc_145 : location_info := LocationInfo file_1 347 2 347 19.
  Definition loc_146 : location_info := LocationInfo file_1 347 20 347 21.
  Definition loc_147 : location_info := LocationInfo file_1 346 2 346 6.
  Definition loc_148 : location_info := LocationInfo file_1 346 2 346 6.
  Definition loc_149 : location_info := LocationInfo file_1 346 7 346 37.
  Definition loc_150 : location_info := LocationInfo file_1 346 39 346 45.
  Definition loc_151 : location_info := LocationInfo file_1 346 40 346 45.
  Definition loc_152 : location_info := LocationInfo file_1 345 2 345 7.
  Definition loc_153 : location_info := LocationInfo file_1 345 10 345 11.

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

  (* Definition of struct [mem_t]. *)
  Program Definition struct_mem_t := {|
    sl_members := [
      (Some "len", it_layout size_t);
      (Some "buffer", void*)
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

  (* Definition of function [alloc]. *)
  Definition impl_alloc : function := {|
    f_args := [
      ("d", void*);
      ("sz", it_layout size_t)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_36 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_36 ((LocInfoE loc_37 (use{IntOp size_t} (LocInfoE loc_38 ("sz")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_39 (use{IntOp size_t} (LocInfoE loc_40 ((LocInfoE loc_41 (!{PtrOp} (LocInfoE loc_42 ("d")))) at{struct_mem_t} "len")))))
        then
        locinfo: loc_33 ;
          Goto "#2"
        else
        locinfo: loc_12 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_12 ;
        LocInfoE loc_23 ((LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ("d")))) at{struct_mem_t} "len") <-{ IntOp size_t }
          LocInfoE loc_26 ((LocInfoE loc_27 (use{IntOp size_t} (LocInfoE loc_28 ((LocInfoE loc_29 (!{PtrOp} (LocInfoE loc_30 ("d")))) at{struct_mem_t} "len")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_31 (use{IntOp size_t} (LocInfoE loc_32 ("sz"))))) ;
        locinfo: loc_13 ;
        Return (LocInfoE loc_14 ((LocInfoE loc_15 (use{PtrOp} (LocInfoE loc_16 ((LocInfoE loc_17 (!{PtrOp} (LocInfoE loc_18 ("d")))) at{struct_mem_t} "buffer")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_19 (use{IntOp size_t} (LocInfoE loc_20 ((LocInfoE loc_21 (!{PtrOp} (LocInfoE loc_22 ("d")))) at{struct_mem_t} "len"))))))
      ]> $
      <[ "#2" :=
        locinfo: loc_33 ;
        Return (LocInfoE loc_34 (NULL))
      ]> $
      <[ "#3" :=
        locinfo: loc_12 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [alloc_from_start]. *)
  Definition impl_alloc_from_start : function := {|
    f_args := [
      ("d", void*);
      ("sz", it_layout size_t)
    ];
    f_local_vars := [
      ("res", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_81 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_81 ((LocInfoE loc_82 (use{IntOp size_t} (LocInfoE loc_83 ("sz")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_84 (use{IntOp size_t} (LocInfoE loc_85 ((LocInfoE loc_86 (!{PtrOp} (LocInfoE loc_87 ("d")))) at{struct_mem_t} "len")))))
        then
        locinfo: loc_78 ;
          Goto "#2"
        else
        locinfo: loc_46 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_46 ;
        LocInfoE loc_68 ((LocInfoE loc_69 (!{PtrOp} (LocInfoE loc_70 ("d")))) at{struct_mem_t} "len") <-{ IntOp size_t }
          LocInfoE loc_71 ((LocInfoE loc_72 (use{IntOp size_t} (LocInfoE loc_73 ((LocInfoE loc_74 (!{PtrOp} (LocInfoE loc_75 ("d")))) at{struct_mem_t} "len")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_76 (use{IntOp size_t} (LocInfoE loc_77 ("sz"))))) ;
        "res" <-{ PtrOp }
          LocInfoE loc_62 (use{PtrOp} (LocInfoE loc_63 ((LocInfoE loc_64 (!{PtrOp} (LocInfoE loc_65 ("d")))) at{struct_mem_t} "buffer"))) ;
        locinfo: loc_48 ;
        LocInfoE loc_52 ((LocInfoE loc_53 (!{PtrOp} (LocInfoE loc_54 ("d")))) at{struct_mem_t} "buffer") <-{ PtrOp }
          LocInfoE loc_55 ((LocInfoE loc_56 (use{PtrOp} (LocInfoE loc_57 ((LocInfoE loc_58 (!{PtrOp} (LocInfoE loc_59 ("d")))) at{struct_mem_t} "buffer")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_60 (use{IntOp size_t} (LocInfoE loc_61 ("sz"))))) ;
        locinfo: loc_49 ;
        Return (LocInfoE loc_50 (use{PtrOp} (LocInfoE loc_51 ("res"))))
      ]> $
      <[ "#2" :=
        locinfo: loc_78 ;
        Return (LocInfoE loc_79 (NULL))
      ]> $
      <[ "#3" :=
        locinfo: loc_46 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [thread_safe_alloc]. *)
  Definition impl_thread_safe_alloc (global_data global_lock global_alloc global_sl_lock global_sl_unlock : loc): function := {|
    f_args := [
      ("size", it_layout size_t)
    ];
    f_local_vars := [
      ("ret", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_90 ;
        expr: (LocInfoE loc_90 (Call (LocInfoE loc_114 (global_sl_lock)) [@{expr} LocInfoE loc_115 (&(LocInfoE loc_116 (global_lock))) ])) ;
        locinfo: loc_91 ;
        annot: (UnlockA) ;
        expr: (LocInfoE loc_111 (&(LocInfoE loc_112 (global_data)))) ;
        "ret" <-{ PtrOp }
          LocInfoE loc_102 (Call (LocInfoE loc_104 (global_alloc)) [@{expr} LocInfoE loc_105 (&(LocInfoE loc_106 (global_data))) ;
          LocInfoE loc_107 (use{IntOp size_t} (LocInfoE loc_108 ("size"))) ]) ;
        locinfo: loc_94 ;
        expr: (LocInfoE loc_94 (Call (LocInfoE loc_99 (global_sl_unlock)) [@{expr} LocInfoE loc_100 (&(LocInfoE loc_101 (global_lock))) ])) ;
        locinfo: loc_95 ;
        Return (LocInfoE loc_96 (use{PtrOp} (LocInfoE loc_97 ("ret"))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [fork]. *)
  Definition impl_fork : function := {|
    f_args := [
      ("fn", void*);
      ("arg", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_119 ;
        expr: (LocInfoE loc_119 (Call (LocInfoE loc_121 (use{PtrOp} (LocInfoE loc_122 ("fn")))) [@{expr} LocInfoE loc_123 (use{PtrOp} (LocInfoE loc_124 ("arg"))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_thread_safe_alloc_fork_fn]. *)
  Definition impl_test_thread_safe_alloc_fork_fn (global_thread_safe_alloc : loc): function := {|
    f_args := [
      ("num", void*)
    ];
    f_local_vars := [
      ("num_int", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "num_int" <-{ PtrOp }
          LocInfoE loc_135 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_135 (use{PtrOp} (LocInfoE loc_136 ("num"))))) ;
        locinfo: loc_128 ;
        expr: (LocInfoE loc_128 (Call (LocInfoE loc_130 (global_thread_safe_alloc)) [@{expr} LocInfoE loc_131 (use{IntOp size_t} (LocInfoE loc_133 (!{PtrOp} (LocInfoE loc_134 ("num_int"))))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_thread_safe_alloc]. *)
  Definition impl_test_thread_safe_alloc (global_param global_fork global_test_thread_safe_alloc_fork_fn global_thread_safe_alloc : loc): function := {|
    f_args := [
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_141 ;
        LocInfoE loc_152 (global_param) <-{ IntOp size_t }
          LocInfoE loc_153 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_153 (i2v 5 i32))) ;
        locinfo: loc_142 ;
        expr: (LocInfoE loc_142 (Call (LocInfoE loc_148 (global_fork)) [@{expr} LocInfoE loc_149 (global_test_thread_safe_alloc_fork_fn) ;
        LocInfoE loc_150 (&(LocInfoE loc_151 (global_param))) ])) ;
        locinfo: loc_143 ;
        expr: (LocInfoE loc_143 (Call (LocInfoE loc_145 (global_thread_safe_alloc)) [@{expr} LocInfoE loc_146 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_146 (i2v 5 i32))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
