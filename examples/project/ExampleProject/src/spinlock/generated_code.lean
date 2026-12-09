import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace ExampleProject.src.spinlock.generated_code
/- Generated from [src/spinlock.c]. -/
section code
  def file_0 : String := "src/spinlock.c"
  def loc_2 : location_info := LocationInfo file_0 14 3 14 18
  def loc_3 : location_info := LocationInfo file_0 14 3 14 13
  def loc_4 : location_info := LocationInfo file_0 14 3 14 7
  def loc_5 : location_info := LocationInfo file_0 14 3 14 7
  def loc_6 : location_info := LocationInfo file_0 14 3 14 17
  def loc_7 : location_info := LocationInfo file_0 14 16 14 17
  def loc_10 : location_info := LocationInfo file_0 18 2 18 21
  def loc_11 : location_info := LocationInfo file_0 20 2 22 3
  def loc_12 : location_info := LocationInfo file_0 20 142 22 3
  def loc_13 : location_info := LocationInfo file_0 21 4 21 17
  def loc_14 : location_info := LocationInfo file_0 21 4 21 12
  def loc_15 : location_info := LocationInfo file_0 21 15 21 16
  def loc_16 : location_info := LocationInfo file_0 20 8 20 140
  def loc_17 : location_info := LocationInfo file_0 20 8 20 128
  def loc_18 : location_info := LocationInfo file_0 20 8 20 57
  def loc_19 : location_info := LocationInfo file_0 20 58 20 69
  def loc_20 : location_info := LocationInfo file_0 20 59 20 69
  def loc_21 : location_info := LocationInfo file_0 20 59 20 63
  def loc_22 : location_info := LocationInfo file_0 20 59 20 63
  def loc_23 : location_info := LocationInfo file_0 20 71 20 80
  def loc_24 : location_info := LocationInfo file_0 20 71 20 80
  def loc_25 : location_info := LocationInfo file_0 20 72 20 80
  def loc_26 : location_info := LocationInfo file_0 20 82 20 83
  def loc_27 : location_info := LocationInfo file_0 20 82 20 83
  def loc_28 : location_info := LocationInfo file_0 20 132 20 140
  def loc_29 : location_info := LocationInfo file_0 20 139 20 140
  def loc_30 : location_info := LocationInfo file_0 18 19 18 20
  def loc_35 : location_info := LocationInfo file_0 27 2 27 72
  def loc_36 : location_info := LocationInfo file_0 27 2 27 33
  def loc_37 : location_info := LocationInfo file_0 27 34 27 45
  def loc_38 : location_info := LocationInfo file_0 27 35 27 45
  def loc_39 : location_info := LocationInfo file_0 27 35 27 39
  def loc_40 : location_info := LocationInfo file_0 27 35 27 39
  def loc_41 : location_info := LocationInfo file_0 27 47 27 48
  def loc_44 : location_info := LocationInfo file_0 43 2 49 2
  def loc_45 : location_info := LocationInfo file_0 43 37 46 2
  def loc_46 : location_info := LocationInfo file_0 44 2 44 13
  def loc_47 : location_info := LocationInfo file_0 45 2 45 13
  def loc_48 : location_info := LocationInfo file_0 45 2 45 9
  def loc_49 : location_info := LocationInfo file_0 45 2 45 9
  def loc_50 : location_info := LocationInfo file_0 45 10 45 11
  def loc_51 : location_info := LocationInfo file_0 45 10 45 11
  def loc_52 : location_info := LocationInfo file_0 44 2 44 9
  def loc_53 : location_info := LocationInfo file_0 44 2 44 9
  def loc_54 : location_info := LocationInfo file_0 44 10 44 11
  def loc_55 : location_info := LocationInfo file_0 44 10 44 11
  def loc_56 : location_info := LocationInfo file_0 46 8 49 2
  def loc_57 : location_info := LocationInfo file_0 47 2 47 13
  def loc_58 : location_info := LocationInfo file_0 48 2 48 13
  def loc_59 : location_info := LocationInfo file_0 48 2 48 9
  def loc_60 : location_info := LocationInfo file_0 48 2 48 9
  def loc_61 : location_info := LocationInfo file_0 48 10 48 11
  def loc_62 : location_info := LocationInfo file_0 48 10 48 11
  def loc_63 : location_info := LocationInfo file_0 47 2 47 9
  def loc_64 : location_info := LocationInfo file_0 47 2 47 9
  def loc_65 : location_info := LocationInfo file_0 47 10 47 11
  def loc_66 : location_info := LocationInfo file_0 47 10 47 11
  def loc_67 : location_info := LocationInfo file_0 43 6 43 35
  def loc_68 : location_info := LocationInfo file_0 43 6 43 19
  def loc_69 : location_info := LocationInfo file_0 43 18 43 19
  def loc_70 : location_info := LocationInfo file_0 43 18 43 19
  def loc_71 : location_info := LocationInfo file_0 43 22 43 35
  def loc_72 : location_info := LocationInfo file_0 43 34 43 35
  def loc_73 : location_info := LocationInfo file_0 43 34 43 35
  def loc_76 : location_info := LocationInfo file_0 32 2 38 2
  def loc_77 : location_info := LocationInfo file_0 32 13 35 2
  def loc_78 : location_info := LocationInfo file_0 33 2 33 13
  def loc_79 : location_info := LocationInfo file_0 34 2 34 13
  def loc_80 : location_info := LocationInfo file_0 34 2 34 9
  def loc_81 : location_info := LocationInfo file_0 34 2 34 9
  def loc_82 : location_info := LocationInfo file_0 34 10 34 11
  def loc_83 : location_info := LocationInfo file_0 34 10 34 11
  def loc_84 : location_info := LocationInfo file_0 33 2 33 9
  def loc_85 : location_info := LocationInfo file_0 33 2 33 9
  def loc_86 : location_info := LocationInfo file_0 33 10 33 11
  def loc_87 : location_info := LocationInfo file_0 33 10 33 11
  def loc_88 : location_info := LocationInfo file_0 35 8 38 2
  def loc_89 : location_info := LocationInfo file_0 36 2 36 13
  def loc_90 : location_info := LocationInfo file_0 37 2 37 13
  def loc_91 : location_info := LocationInfo file_0 37 2 37 9
  def loc_92 : location_info := LocationInfo file_0 37 2 37 9
  def loc_93 : location_info := LocationInfo file_0 37 10 37 11
  def loc_94 : location_info := LocationInfo file_0 37 10 37 11
  def loc_95 : location_info := LocationInfo file_0 36 2 36 9
  def loc_96 : location_info := LocationInfo file_0 36 2 36 9
  def loc_97 : location_info := LocationInfo file_0 36 10 36 11
  def loc_98 : location_info := LocationInfo file_0 36 10 36 11
  def loc_99 : location_info := LocationInfo file_0 32 6 32 11
  def loc_100 : location_info := LocationInfo file_0 32 6 32 7
  def loc_101 : location_info := LocationInfo file_0 32 6 32 7
  def loc_102 : location_info := LocationInfo file_0 32 10 32 11
  def loc_103 : location_info := LocationInfo file_0 32 10 32 11

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [atomic_flag]. -/
  def struct_atomic_flag : struct_layout := {
    sl_members := [
      (some "_Value", bool_layout)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [spinlock]. -/
  def struct_spinlock : struct_layout := {
    sl_members := [
      (some "lock", bool_layout)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [sl_init]. -/
  def impl_sl_init : function := {
    f_args := [
      ("lock", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        LocInfoE loc_3 ((LocInfoE loc_4 (!{PtrOp} (LocInfoE loc_5 ("lock")))) at{struct_spinlock} "lock") <-{ BoolOp, ScOrd }
          LocInfoE loc_7 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_7 (i2v 0 i32))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [sl_lock]. -/
  def impl_sl_lock : function := {
    f_args := [
      ("lock", void*)
    ],
    f_local_vars := [
      ("expected", bool_layout)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "expected" <-{ BoolOp }
          LocInfoE loc_30 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_30 (i2v 0 i32))) ;
        locinfo: loc_11 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_16 ;
        if{IntOp i32, none}: LocInfoE loc_16 ((LocInfoE loc_17 (UnOp (CastOp <| IntOp i32) (BoolOp) (LocInfoE loc_17 (CAS
                             (BoolOp)
                             (LocInfoE loc_19 (&(LocInfoE loc_20 ((LocInfoE loc_21 (!{PtrOp} (LocInfoE loc_22 ("lock")))) at{struct_spinlock} "lock"))))
                             (LocInfoE loc_23 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_24 (&(LocInfoE loc_25 ("expected"))))))
                             (LocInfoE loc_26 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_27 (i2v 1 i32)))))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_28 (UnOp (CastOp <| IntOp i32) (BoolOp) (LocInfoE loc_28 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_29 (i2v 0 i32)))))))
        then
        locinfo: loc_13 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_13 ;
        LocInfoE loc_14 ("expected") <-{ BoolOp }
          LocInfoE loc_15 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_15 (i2v 0 i32))) ;
        locinfo: loc_11 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        Return (VOID)
      ]> ∅)))
    )
  }

  /- Definition of function [sl_unlock]. -/
  def impl_sl_unlock : function := {
    f_args := [
      ("lock", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_35 ;
        LocInfoE loc_38 ((LocInfoE loc_39 (!{PtrOp} (LocInfoE loc_40 ("lock")))) at{struct_spinlock} "lock") <-{ BoolOp, ScOrd }
          LocInfoE loc_41 (UnOp (CastOp <| BoolOp) (IntOp i32) (LocInfoE loc_41 (i2v 0 i32))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [sl_lock_both]. -/
  def impl_sl_lock_both (global_sl_lock : loc): function := {
    f_args := [
      ("a", void*),
      ("b", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_67 ;
        if{IntOp i32, none}: LocInfoE loc_67 ((LocInfoE loc_68 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_69 (use{PtrOp} (LocInfoE loc_70 ("a")))))) <{IntOp uintptr_t, IntOp uintptr_t, i32} (LocInfoE loc_71 (UnOp (CastOp <| IntOp uintptr_t) (PtrOp) (LocInfoE loc_72 (use{PtrOp} (LocInfoE loc_73 ("b")))))))
        then
        locinfo: loc_46 ;
          Goto "#1"
        else
        locinfo: loc_57 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_46 ;
        expr: (LocInfoE loc_46 (Call (LocInfoE loc_53 (global_sl_lock)) [ LocInfoE loc_54 (use{PtrOp} (LocInfoE loc_55 ("a"))) ])) ;
        locinfo: loc_47 ;
        expr: (LocInfoE loc_47 (Call (LocInfoE loc_49 (global_sl_lock)) [ LocInfoE loc_50 (use{PtrOp} (LocInfoE loc_51 ("b"))) ])) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_57 ;
        expr: (LocInfoE loc_57 (Call (LocInfoE loc_64 (global_sl_lock)) [ LocInfoE loc_65 (use{PtrOp} (LocInfoE loc_66 ("b"))) ])) ;
        locinfo: loc_58 ;
        expr: (LocInfoE loc_58 (Call (LocInfoE loc_60 (global_sl_lock)) [ LocInfoE loc_61 (use{PtrOp} (LocInfoE loc_62 ("a"))) ])) ;
        Return (VOID)
      ]> ∅))
    )
  }

  /- Definition of function [sl_lock_both_same_prov]. -/
  def impl_sl_lock_both_same_prov (global_sl_lock : loc): function := {
    f_args := [
      ("a", void*),
      ("b", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_99 ;
        if{IntOp i32, none}: LocInfoE loc_99 ((LocInfoE loc_100 (use{PtrOp} (LocInfoE loc_101 ("a")))) <{PtrOp, PtrOp, i32} (LocInfoE loc_102 (use{PtrOp} (LocInfoE loc_103 ("b")))))
        then
        locinfo: loc_78 ;
          Goto "#1"
        else
        locinfo: loc_89 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_78 ;
        expr: (LocInfoE loc_78 (Call (LocInfoE loc_85 (global_sl_lock)) [ LocInfoE loc_86 (use{PtrOp} (LocInfoE loc_87 ("a"))) ])) ;
        locinfo: loc_79 ;
        expr: (LocInfoE loc_79 (Call (LocInfoE loc_81 (global_sl_lock)) [ LocInfoE loc_82 (use{PtrOp} (LocInfoE loc_83 ("b"))) ])) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_89 ;
        expr: (LocInfoE loc_89 (Call (LocInfoE loc_96 (global_sl_lock)) [ LocInfoE loc_97 (use{PtrOp} (LocInfoE loc_98 ("b"))) ])) ;
        locinfo: loc_90 ;
        expr: (LocInfoE loc_90 (Call (LocInfoE loc_92 (global_sl_lock)) [ LocInfoE loc_93 (use{PtrOp} (LocInfoE loc_94 ("a"))) ])) ;
        Return (VOID)
      ]> ∅))
    )
  }
end code
end ExampleProject.src.spinlock.generated_code
