import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.linux.casestudies.early_alloc.generated_code
/- Generated from [linux/casestudies/early_alloc.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section code
  def file_0 : String := "linux/casestudies/early_alloc.c"
  def loc_2 : location_info := LocationInfo file_0 23 1 23 27
  def loc_3 : location_info := LocationInfo file_0 23 8 23 26
  def loc_4 : location_info := LocationInfo file_0 23 8 23 20
  def loc_5 : location_info := LocationInfo file_0 23 9 23 12
  def loc_6 : location_info := LocationInfo file_0 23 9 23 12
  def loc_7 : location_info := LocationInfo file_0 23 15 23 19
  def loc_8 : location_info := LocationInfo file_0 23 15 23 19
  def loc_9 : location_info := LocationInfo file_0 23 24 23 26
  def loc_12 : location_info := LocationInfo file_0 33 1 33 25
  def loc_13 : location_info := LocationInfo file_0 34 1 34 13
  def loc_14 : location_info := LocationInfo file_0 35 1 38 2
  def loc_15 : location_info := LocationInfo file_0 39 1 39 24
  def loc_16 : location_info := LocationInfo file_0 40 1 40 20
  def loc_17 : location_info := LocationInfo file_0 40 8 40 19
  def loc_18 : location_info := LocationInfo file_0 40 16 40 19
  def loc_19 : location_info := LocationInfo file_0 40 16 40 19
  def loc_20 : location_info := LocationInfo file_0 39 1 39 11
  def loc_21 : location_info := LocationInfo file_0 39 1 39 11
  def loc_22 : location_info := LocationInfo file_0 39 12 39 22
  def loc_23 : location_info := LocationInfo file_0 39 19 39 22
  def loc_24 : location_info := LocationInfo file_0 39 19 39 22
  def loc_25 : location_info := LocationInfo file_0 35 16 38 2
  def loc_26 : location_info := LocationInfo file_0 36 2 36 12
  def loc_27 : location_info := LocationInfo file_0 37 2 37 24
  def loc_28 : location_info := LocationInfo file_0 37 9 37 23
  def loc_29 : location_info := LocationInfo file_0 36 2 36 5
  def loc_30 : location_info := LocationInfo file_0 36 8 36 11
  def loc_31 : location_info := LocationInfo file_0 36 8 36 11
  def loc_32 : location_info := LocationInfo file_0 35 1 38 2
  def loc_33 : location_info := LocationInfo file_0 35 5 35 14
  def loc_34 : location_info := LocationInfo file_0 35 5 35 8
  def loc_35 : location_info := LocationInfo file_0 35 5 35 8
  def loc_36 : location_info := LocationInfo file_0 35 11 35 14
  def loc_37 : location_info := LocationInfo file_0 35 11 35 14
  def loc_38 : location_info := LocationInfo file_0 34 1 34 4
  def loc_39 : location_info := LocationInfo file_0 34 1 34 13
  def loc_40 : location_info := LocationInfo file_0 34 1 34 13
  def loc_41 : location_info := LocationInfo file_0 34 1 34 4
  def loc_42 : location_info := LocationInfo file_0 34 8 34 12
  def loc_43 : location_info := LocationInfo file_0 33 21 33 24
  def loc_44 : location_info := LocationInfo file_0 33 21 33 24
  def loc_49 : location_info := LocationInfo file_0 45 1 45 13
  def loc_50 : location_info := LocationInfo file_0 46 1 46 19
  def loc_51 : location_info := LocationInfo file_0 47 1 47 12
  def loc_52 : location_info := LocationInfo file_0 47 1 47 4
  def loc_53 : location_info := LocationInfo file_0 47 7 47 11
  def loc_54 : location_info := LocationInfo file_0 47 7 47 11
  def loc_55 : location_info := LocationInfo file_0 46 1 46 4
  def loc_56 : location_info := LocationInfo file_0 46 7 46 18
  def loc_57 : location_info := LocationInfo file_0 46 7 46 11
  def loc_58 : location_info := LocationInfo file_0 46 7 46 11
  def loc_59 : location_info := LocationInfo file_0 46 14 46 18
  def loc_60 : location_info := LocationInfo file_0 46 14 46 18
  def loc_61 : location_info := LocationInfo file_0 45 1 45 5
  def loc_62 : location_info := LocationInfo file_0 45 8 45 12
  def loc_63 : location_info := LocationInfo file_0 45 8 45 12
  def loc_66 : location_info := LocationInfo file_0 78 1 80 2
  def loc_67 : location_info := LocationInfo file_0 82 1 82 27
  def loc_68 : location_info := LocationInfo file_0 83 1 83 14
  def loc_69 : location_info := LocationInfo file_0 84 1 84 15
  def loc_70 : location_info := LocationInfo file_0 85 1 85 24
  def loc_71 : location_info := LocationInfo file_0 86 1 86 20
  def loc_72 : location_info := LocationInfo file_0 86 8 86 19
  def loc_73 : location_info := LocationInfo file_0 86 16 86 19
  def loc_74 : location_info := LocationInfo file_0 86 16 86 19
  def loc_75 : location_info := LocationInfo file_0 85 1 85 11
  def loc_76 : location_info := LocationInfo file_0 85 1 85 11
  def loc_77 : location_info := LocationInfo file_0 85 12 85 22
  def loc_78 : location_info := LocationInfo file_0 85 19 85 22
  def loc_79 : location_info := LocationInfo file_0 85 19 85 22
  def loc_80 : location_info := LocationInfo file_0 84 1 84 6
  def loc_81 : location_info := LocationInfo file_0 84 1 84 15
  def loc_82 : location_info := LocationInfo file_0 84 1 84 15
  def loc_83 : location_info := LocationInfo file_0 84 1 84 6
  def loc_84 : location_info := LocationInfo file_0 84 10 84 14
  def loc_85 : location_info := LocationInfo file_0 83 1 83 5
  def loc_86 : location_info := LocationInfo file_0 83 1 83 14
  def loc_87 : location_info := LocationInfo file_0 83 1 83 14
  def loc_88 : location_info := LocationInfo file_0 83 1 83 5
  def loc_89 : location_info := LocationInfo file_0 83 9 83 13
  def loc_90 : location_info := LocationInfo file_0 82 22 82 26
  def loc_91 : location_info := LocationInfo file_0 82 22 82 26
  def loc_94 : location_info := LocationInfo file_0 78 36 80 2
  def loc_95 : location_info := LocationInfo file_0 79 2 79 24
  def loc_96 : location_info := LocationInfo file_0 79 9 79 23
  def loc_97 : location_info := LocationInfo file_0 78 1 80 2
  def loc_98 : location_info := LocationInfo file_0 78 5 78 34
  def loc_99 : location_info := LocationInfo file_0 78 5 78 10
  def loc_100 : location_info := LocationInfo file_0 78 5 78 10
  def loc_101 : location_info := LocationInfo file_0 78 14 78 34
  def loc_102 : location_info := LocationInfo file_0 78 30 78 34
  def loc_105 : location_info := LocationInfo file_0 100 1 100 14
  def loc_106 : location_info := LocationInfo file_0 101 1 101 14
  def loc_107 : location_info := LocationInfo file_0 102 1 102 13
  def loc_108 : location_info := LocationInfo file_0 102 1 102 5
  def loc_109 : location_info := LocationInfo file_0 102 8 102 12
  def loc_110 : location_info := LocationInfo file_0 102 8 102 12
  def loc_111 : location_info := LocationInfo file_0 101 1 101 6
  def loc_112 : location_info := LocationInfo file_0 101 9 101 13
  def loc_113 : location_info := LocationInfo file_0 101 9 101 13
  def loc_114 : location_info := LocationInfo file_0 100 1 100 6
  def loc_115 : location_info := LocationInfo file_0 100 9 100 13
  def loc_116 : location_info := LocationInfo file_0 100 9 100 13

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [hyp_early_alloc_nr_pages]. -/
  def impl_hyp_early_alloc_nr_pages (global_base global_cur : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 ((LocInfoE loc_4 ((LocInfoE loc_5 (use{IntOp u64} (LocInfoE loc_6 (global_cur)))) -{IntOp u64, IntOp u64} (LocInfoE loc_7 (use{IntOp u64} (LocInfoE loc_8 (global_base)))))) >>{IntOp u64, IntOp u64} (LocInfoE loc_9 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_9 (i2v 12 i32))))))
      ]> ∅
    )
  }

  /- Definition of function [hyp_early_alloc_page]. -/
  def impl_hyp_early_alloc_page (global_cur global_end global_clear_page : loc): function := {
    f_args := [
      ("arg", void*)
    ],
    f_local_vars := [
      ("ret", it_layout u64)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "ret" <-{ IntOp u64 }
          LocInfoE loc_43 (use{IntOp u64} (LocInfoE loc_44 (global_cur))) ;
        locinfo: loc_13 ;
        LocInfoE loc_38 (global_cur) <-{ IntOp u64 }
          LocInfoE loc_39 ((LocInfoE loc_40 (use{IntOp u64} (LocInfoE loc_41 (global_cur)))) +{IntOp u64, IntOp u64} (LocInfoE loc_42 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_42 (i2v 4096 i32))))) ;
        locinfo: loc_33 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_33 ((LocInfoE loc_34 (use{IntOp u64} (LocInfoE loc_35 (global_cur)))) >{IntOp u64, IntOp u64, i32} (LocInfoE loc_36 (use{IntOp u64} (LocInfoE loc_37 (global_end)))))
        then
        locinfo: loc_26 ;
          Goto "#2"
        else
        locinfo: loc_15 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_15 ;
        expr: (LocInfoE loc_15 (Call (LocInfoE loc_21 (global_clear_page)) [ LocInfoE loc_22 (UnOp (CastOp <| PtrOp) (IntOp u64) (LocInfoE loc_23 (use{IntOp u64} (LocInfoE loc_24 ("ret"))))) ])) ;
        locinfo: loc_16 ;
        Return (LocInfoE loc_17 (UnOp (CastOp <| PtrOp) (IntOp u64) (LocInfoE loc_18 (use{IntOp u64} (LocInfoE loc_19 ("ret"))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_26 ;
        LocInfoE loc_29 (global_cur) <-{ IntOp u64 }
          LocInfoE loc_30 (use{IntOp u64} (LocInfoE loc_31 ("ret"))) ;
        locinfo: loc_27 ;
        Return (LocInfoE loc_28 (NULL))
      ]> (
      <[ "#3" :=
        locinfo: loc_15 ;
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [hyp_early_alloc_init]. -/
  def impl_hyp_early_alloc_init (global_base global_cur global_end : loc): function := {
    f_args := [
      ("virt", it_layout u64),
      ("size", it_layout u64)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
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
      ]> ∅
    )
  }

  /- Definition of function [hyp_early_alloc_page1]. -/
  def impl_hyp_early_alloc_page1 (global_cur1 global_size1 global_clear_page : loc): function := {
    f_args := [
      ("arg", void*)
    ],
    f_local_vars := [
      ("ret", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_98 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_98 ((LocInfoE loc_99 (use{IntOp u64} (LocInfoE loc_100 (global_size1)))) ≤{IntOp u64, IntOp u64, i32} (LocInfoE loc_101 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_102 (i2v 4096 i32)))))
        then
        locinfo: loc_95 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#1" :=
        "ret" <-{ PtrOp }
          LocInfoE loc_90 (use{PtrOp} (LocInfoE loc_91 (global_cur1))) ;
        locinfo: loc_68 ;
        LocInfoE loc_85 (global_cur1) <-{ PtrOp }
          LocInfoE loc_86 ((LocInfoE loc_87 (use{PtrOp} (LocInfoE loc_88 (global_cur1)))) at_offset{it_layout u8, PtrOp, IntOp i32} (LocInfoE loc_89 (i2v 4096 i32))) ;
        locinfo: loc_69 ;
        LocInfoE loc_80 (global_size1) <-{ IntOp u64 }
          LocInfoE loc_81 ((LocInfoE loc_82 (use{IntOp u64} (LocInfoE loc_83 (global_size1)))) -{IntOp u64, IntOp u64} (LocInfoE loc_84 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_84 (i2v 4096 i32))))) ;
        locinfo: loc_70 ;
        expr: (LocInfoE loc_70 (Call (LocInfoE loc_76 (global_clear_page)) [ LocInfoE loc_77 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_78 (use{PtrOp} (LocInfoE loc_79 ("ret"))))) ])) ;
        locinfo: loc_71 ;
        Return (LocInfoE loc_72 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_73 (use{PtrOp} (LocInfoE loc_74 ("ret"))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_95 ;
        Return (LocInfoE loc_96 (NULL))
      ]> (
      <[ "#3" :=
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [hyp_early_alloc_init1]. -/
  def impl_hyp_early_alloc_init1 (global_base1 global_cur1 global_size1 : loc): function := {
    f_args := [
      ("virt", void*),
      ("size", it_layout u64)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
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
      ]> ∅
    )
  }
end code
end RefinedCExamples.linux.casestudies.early_alloc.generated_code
