import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.linux.pkvm.spinlock.generated_code
/- Generated from [linux/pkvm/spinlock.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section code
  def file_0 : String := "linux/pkvm/spinlock.c"
  def loc_2 : location_info := LocationInfo file_0 38 2 38 18
  def loc_3 : location_info := LocationInfo file_0 39 2 39 17
  def loc_4 : location_info := LocationInfo file_0 39 2 39 12
  def loc_5 : location_info := LocationInfo file_0 39 2 39 6
  def loc_6 : location_info := LocationInfo file_0 39 2 39 6
  def loc_7 : location_info := LocationInfo file_0 39 2 39 16
  def loc_8 : location_info := LocationInfo file_0 39 15 39 16
  def loc_9 : location_info := LocationInfo file_0 38 2 38 13
  def loc_10 : location_info := LocationInfo file_0 38 2 38 6
  def loc_11 : location_info := LocationInfo file_0 38 2 38 6
  def loc_12 : location_info := LocationInfo file_0 38 2 38 17
  def loc_13 : location_info := LocationInfo file_0 38 16 38 17
  def loc_16 : location_info := LocationInfo file_0 45 2 45 15
  def loc_17 : location_info := LocationInfo file_0 46 2 46 19
  def loc_18 : location_info := LocationInfo file_0 49 2 58 19
  def loc_19 : location_info := LocationInfo file_0 61 2 61 32
  def loc_20 : location_info := LocationInfo file_0 61 30 61 32
  def loc_21 : location_info := LocationInfo file_0 61 8 61 29
  def loc_22 : location_info := LocationInfo file_0 61 8 61 19
  def loc_23 : location_info := LocationInfo file_0 61 8 61 19
  def loc_24 : location_info := LocationInfo file_0 61 8 61 12
  def loc_25 : location_info := LocationInfo file_0 61 8 61 12
  def loc_26 : location_info := LocationInfo file_0 61 23 61 29
  def loc_27 : location_info := LocationInfo file_0 61 23 61 29
  def loc_29 : location_info := LocationInfo file_0 49 5 58 3
  def loc_30 : location_info := LocationInfo file_0 51 4 53 45
  def loc_31 : location_info := LocationInfo file_0 56 4 56 22
  def loc_32 : location_info := LocationInfo file_0 57 4 57 135
  def loc_33 : location_info := LocationInfo file_0 57 4 57 10
  def loc_34 : location_info := LocationInfo file_0 57 13 57 134
  def loc_35 : location_info := LocationInfo file_0 57 13 57 62
  def loc_36 : location_info := LocationInfo file_0 57 63 57 74
  def loc_37 : location_info := LocationInfo file_0 57 64 57 74
  def loc_38 : location_info := LocationInfo file_0 57 64 57 68
  def loc_39 : location_info := LocationInfo file_0 57 64 57 68
  def loc_40 : location_info := LocationInfo file_0 57 76 57 83
  def loc_41 : location_info := LocationInfo file_0 57 76 57 83
  def loc_42 : location_info := LocationInfo file_0 57 77 57 83
  def loc_43 : location_info := LocationInfo file_0 57 85 57 89
  def loc_44 : location_info := LocationInfo file_0 57 85 57 89
  def loc_45 : location_info := LocationInfo file_0 57 85 57 89
  def loc_46 : location_info := LocationInfo file_0 56 4 56 8
  def loc_47 : location_info := LocationInfo file_0 56 11 56 21
  def loc_48 : location_info := LocationInfo file_0 56 11 56 17
  def loc_49 : location_info := LocationInfo file_0 56 11 56 17
  def loc_50 : location_info := LocationInfo file_0 56 20 56 21
  def loc_52 : location_info := LocationInfo file_0 51 7 53 5
  def loc_53 : location_info := LocationInfo file_0 52 6 52 26
  def loc_54 : location_info := LocationInfo file_0 52 6 52 12
  def loc_55 : location_info := LocationInfo file_0 52 15 52 25
  def loc_56 : location_info := LocationInfo file_0 52 15 52 25
  def loc_57 : location_info := LocationInfo file_0 52 15 52 19
  def loc_58 : location_info := LocationInfo file_0 52 15 52 19
  def loc_59 : location_info := LocationInfo file_0 53 12 53 43
  def loc_60 : location_info := LocationInfo file_0 53 12 53 18
  def loc_61 : location_info := LocationInfo file_0 53 12 53 18
  def loc_62 : location_info := LocationInfo file_0 53 22 53 43
  def loc_63 : location_info := LocationInfo file_0 58 10 58 17
  def loc_65 : location_info := LocationInfo file_0 58 11 58 17
  def loc_66 : location_info := LocationInfo file_0 58 11 58 17
  def loc_69 : location_info := LocationInfo file_0 68 2 68 27
  def loc_70 : location_info := LocationInfo file_0 71 2 80 3
  def loc_71 : location_info := LocationInfo file_0 71 43 77 3
  def loc_72 : location_info := LocationInfo file_0 73 4 73 20
  def loc_73 : location_info := LocationInfo file_0 76 4 76 19
  def loc_74 : location_info := LocationInfo file_0 76 4 76 14
  def loc_75 : location_info := LocationInfo file_0 76 4 76 8
  def loc_76 : location_info := LocationInfo file_0 76 4 76 8
  def loc_77 : location_info := LocationInfo file_0 76 4 76 18
  def loc_78 : location_info := LocationInfo file_0 76 17 76 18
  def loc_79 : location_info := LocationInfo file_0 73 4 73 15
  def loc_80 : location_info := LocationInfo file_0 73 4 73 8
  def loc_81 : location_info := LocationInfo file_0 73 4 73 8
  def loc_82 : location_info := LocationInfo file_0 73 4 73 19
  def loc_83 : location_info := LocationInfo file_0 73 18 73 19
  def loc_84 : location_info := LocationInfo file_0 77 9 80 3
  def loc_85 : location_info := LocationInfo file_0 79 4 79 29
  def loc_86 : location_info := LocationInfo file_0 79 4 79 15
  def loc_87 : location_info := LocationInfo file_0 79 4 79 8
  def loc_88 : location_info := LocationInfo file_0 79 4 79 8
  def loc_89 : location_info := LocationInfo file_0 79 4 79 28
  def loc_90 : location_info := LocationInfo file_0 79 18 79 28
  def loc_91 : location_info := LocationInfo file_0 79 18 79 24
  def loc_92 : location_info := LocationInfo file_0 79 18 79 24
  def loc_93 : location_info := LocationInfo file_0 79 27 79 28
  def loc_94 : location_info := LocationInfo file_0 71 5 71 42
  def loc_95 : location_info := LocationInfo file_0 71 5 71 11
  def loc_96 : location_info := LocationInfo file_0 71 5 71 11
  def loc_97 : location_info := LocationInfo file_0 71 15 71 42
  def loc_98 : location_info := LocationInfo file_0 71 17 71 36
  def loc_99 : location_info := LocationInfo file_0 71 39 71 40
  def loc_100 : location_info := LocationInfo file_0 68 15 68 26
  def loc_101 : location_info := LocationInfo file_0 68 15 68 26
  def loc_102 : location_info := LocationInfo file_0 68 15 68 19
  def loc_103 : location_info := LocationInfo file_0 68 15 68 19

  /- Definition of struct [__cerbty_unnamed_tag_31]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_31 : struct_layout := {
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

  /- Definition of struct [hyp_spinlock]. -/
  def struct_hyp_spinlock : struct_layout := {
    sl_members := [
      (some "owner", it_layout u16),
      (some "next", it_layout u16)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [hyp_spin_lock_init]. -/
  def impl_hyp_spin_lock_init : function := {
    f_args := [
      ("lock", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        LocInfoE loc_9 ((LocInfoE loc_10 (!{PtrOp} (LocInfoE loc_11 ("lock")))) at{struct_hyp_spinlock} "owner") <-{ IntOp u16, ScOrd }
          LocInfoE loc_13 (UnOp (CastOp <| IntOp u16) (IntOp i32) (LocInfoE loc_13 (i2v 0 i32))) ;
        locinfo: loc_3 ;
        LocInfoE loc_4 ((LocInfoE loc_5 (!{PtrOp} (LocInfoE loc_6 ("lock")))) at{struct_hyp_spinlock} "next") <-{ IntOp u16, ScOrd }
          LocInfoE loc_8 (UnOp (CastOp <| IntOp u16) (IntOp i32) (LocInfoE loc_8 (i2v 0 i32))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [hyp_spin_lock]. -/
  def impl_hyp_spin_lock : function := {
    f_args := [
      ("lock", void*)
    ],
    f_local_vars := [
      ("got_it", bool_layout),
      ("ticket", it_layout u16),
      ("next", it_layout u16)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_18 ;
        Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_63 ;
        if{IntOp i32, none}: LocInfoE loc_63 ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_65 (UnOp (CastOp <| IntOp i32) (BoolOp) (LocInfoE loc_65 (use{BoolOp} (LocInfoE loc_66 ("got_it")))))))
        then
        locinfo: loc_18 ;
          Goto "#2"
        else
        locinfo: loc_19 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_30 ;
        Goto "#8"
      ]> (
      <[ "#3" :=
        locinfo: loc_19 ;
        Goto "#4"
      ]> (
      <[ "#4" :=
        locinfo: loc_21 ;
        if{IntOp i32, none}: LocInfoE loc_21 ((LocInfoE loc_22 (UnOp (CastOp <| IntOp i32) (IntOp u16) (LocInfoE loc_22 (use{IntOp u16, ScOrd} (LocInfoE loc_23 ((LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ("lock")))) at{struct_hyp_spinlock} "owner")))))) !={IntOp i32, IntOp i32, i32} (LocInfoE loc_26 (UnOp (CastOp <| IntOp i32) (IntOp u16) (LocInfoE loc_26 (use{IntOp u16} (LocInfoE loc_27 ("ticket")))))))
        then
        locinfo: loc_19 ;
          Goto "#5"
        else
        Goto "#6"
      ]> (
      <[ "#5" :=
        locinfo: loc_19 ;
        Goto "#4"
      ]> (
      <[ "#6" :=
        Return (VOID)
      ]> (
      <[ "#7" :=
        locinfo: loc_59 ;
        if{IntOp i32, none}: LocInfoE loc_59 ((LocInfoE loc_60 (UnOp (CastOp <| IntOp i32) (IntOp u16) (LocInfoE loc_60 (use{IntOp u16} (LocInfoE loc_61 ("ticket")))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_62 (UnOp (CastOp <| IntOp i32) (IntOp u16) (LocInfoE loc_62 (i2v (max_int u16) u16)))))
        then
        locinfo: loc_30 ;
          Goto "#8"
        else
        locinfo: loc_31 ;
          Goto "#9"
      ]> (
      <[ "#8" :=
        locinfo: loc_53 ;
        LocInfoE loc_54 ("ticket") <-{ IntOp u16 }
          LocInfoE loc_55 (use{IntOp u16, ScOrd} (LocInfoE loc_56 ((LocInfoE loc_57 (!{PtrOp} (LocInfoE loc_58 ("lock")))) at{struct_hyp_spinlock} "next"))) ;
        Goto "#7"
      ]> (
      <[ "#9" :=
        locinfo: loc_31 ;
        LocInfoE loc_46 ("next") <-{ IntOp u16 }
          LocInfoE loc_47 (UnOp (CastOp <| IntOp u16) (IntOp i32) (LocInfoE loc_47 ((LocInfoE loc_48 (UnOp (CastOp <| IntOp i32) (IntOp u16) (LocInfoE loc_48 (use{IntOp u16} (LocInfoE loc_49 ("ticket")))))) +{IntOp i32, IntOp i32} (LocInfoE loc_50 (i2v 1 i32))))) ;
        locinfo: loc_32 ;
        LocInfoE loc_33 ("got_it") <-{ BoolOp } LocInfoE loc_34 (CAS
          (IntOp u16)
          (LocInfoE loc_36 (&(LocInfoE loc_37 ((LocInfoE loc_38 (!{PtrOp} (LocInfoE loc_39 ("lock")))) at{struct_hyp_spinlock} "next"))))
          (LocInfoE loc_40 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_41 (&(LocInfoE loc_42 ("ticket"))))))
          (LocInfoE loc_43 (UnOp (CastOp <| IntOp u16) (IntOp u16) (LocInfoE loc_44 (use{IntOp u16} (LocInfoE loc_45 ("next"))))))) ;
        Goto "#1"
      ]> ∅)))))))))
    )
  }

  /- Definition of function [hyp_spin_unlock]. -/
  def impl_hyp_spin_unlock : function := {
    f_args := [
      ("lock", void*)
    ],
    f_local_vars := [
      ("ticket", it_layout u16)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "ticket" <-{ IntOp u16 }
          LocInfoE loc_100 (use{IntOp u16, ScOrd} (LocInfoE loc_101 ((LocInfoE loc_102 (!{PtrOp} (LocInfoE loc_103 ("lock")))) at{struct_hyp_spinlock} "owner"))) ;
        locinfo: loc_94 ;
        if{IntOp i32, none}: LocInfoE loc_94 ((LocInfoE loc_95 (UnOp (CastOp <| IntOp i32) (IntOp u16) (LocInfoE loc_95 (use{IntOp u16} (LocInfoE loc_96 ("ticket")))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_97 ((LocInfoE loc_98 (UnOp (CastOp <| IntOp i32) (IntOp u16) (LocInfoE loc_98 (i2v (max_int u16) u16)))) -{IntOp i32, IntOp i32} (LocInfoE loc_99 (i2v 1 i32)))))
        then
        locinfo: loc_72 ;
          Goto "#1"
        else
        locinfo: loc_85 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_72 ;
        LocInfoE loc_79 ((LocInfoE loc_80 (!{PtrOp} (LocInfoE loc_81 ("lock")))) at{struct_hyp_spinlock} "owner") <-{ IntOp u16, ScOrd }
          LocInfoE loc_83 (UnOp (CastOp <| IntOp u16) (IntOp i32) (LocInfoE loc_83 (i2v 0 i32))) ;
        locinfo: loc_73 ;
        LocInfoE loc_74 ((LocInfoE loc_75 (!{PtrOp} (LocInfoE loc_76 ("lock")))) at{struct_hyp_spinlock} "next") <-{ IntOp u16, ScOrd }
          LocInfoE loc_78 (UnOp (CastOp <| IntOp u16) (IntOp i32) (LocInfoE loc_78 (i2v 0 i32))) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_85 ;
        LocInfoE loc_86 ((LocInfoE loc_87 (!{PtrOp} (LocInfoE loc_88 ("lock")))) at{struct_hyp_spinlock} "owner") <-{ IntOp u16, ScOrd }
          LocInfoE loc_90 (UnOp (CastOp <| IntOp u16) (IntOp i32) (LocInfoE loc_90 ((LocInfoE loc_91 (UnOp (CastOp <| IntOp i32) (IntOp u16) (LocInfoE loc_91 (use{IntOp u16} (LocInfoE loc_92 ("ticket")))))) +{IntOp i32, IntOp i32} (LocInfoE loc_93 (i2v 1 i32))))) ;
        Return (VOID)
      ]> ∅))
    )
  }
end code
end RefinedCExamples.linux.pkvm.spinlock.generated_code
