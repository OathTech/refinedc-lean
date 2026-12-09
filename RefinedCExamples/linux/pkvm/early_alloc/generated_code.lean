import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.linux.pkvm.early_alloc.generated_code
/- Generated from [linux/pkvm/early_alloc.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "linux/pkvm/early_alloc.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 67 2 67 40
  def loc_12 : location_info := LocationInfo file_1 67 9 67 39
  def loc_13 : location_info := LocationInfo file_1 67 9 67 33
  def loc_14 : location_info := LocationInfo file_1 67 10 67 19
  def loc_15 : location_info := LocationInfo file_1 67 10 67 19
  def loc_16 : location_info := LocationInfo file_1 67 11 67 14
  def loc_17 : location_info := LocationInfo file_1 67 22 67 32
  def loc_18 : location_info := LocationInfo file_1 67 22 67 32
  def loc_19 : location_info := LocationInfo file_1 67 23 67 26
  def loc_20 : location_info := LocationInfo file_1 67 37 67 39
  def loc_23 : location_info := LocationInfo file_1 80 2 80 40
  def loc_24 : location_info := LocationInfo file_1 81 2 81 59
  def loc_25 : location_info := LocationInfo file_1 83 2 84 26
  def loc_26 : location_info := LocationInfo file_1 86 2 87 26
  def loc_27 : location_info := LocationInfo file_1 89 2 89 20
  def loc_28 : location_info := LocationInfo file_1 90 2 90 23
  def loc_29 : location_info := LocationInfo file_1 92 2 92 13
  def loc_30 : location_info := LocationInfo file_1 92 9 92 12
  def loc_31 : location_info := LocationInfo file_1 92 9 92 12
  def loc_32 : location_info := LocationInfo file_1 90 2 90 8
  def loc_33 : location_info := LocationInfo file_1 90 2 90 8
  def loc_34 : location_info := LocationInfo file_1 90 9 90 12
  def loc_35 : location_info := LocationInfo file_1 90 9 90 12
  def loc_36 : location_info := LocationInfo file_1 90 14 90 15
  def loc_37 : location_info := LocationInfo file_1 90 17 90 21
  def loc_38 : location_info := LocationInfo file_1 90 17 90 21
  def loc_39 : location_info := LocationInfo file_1 89 2 89 11
  def loc_40 : location_info := LocationInfo file_1 89 3 89 6
  def loc_41 : location_info := LocationInfo file_1 89 2 89 20
  def loc_42 : location_info := LocationInfo file_1 89 2 89 20
  def loc_43 : location_info := LocationInfo file_1 89 2 89 11
  def loc_44 : location_info := LocationInfo file_1 89 3 89 6
  def loc_45 : location_info := LocationInfo file_1 89 15 89 19
  def loc_46 : location_info := LocationInfo file_1 89 15 89 19
  def loc_47 : location_info := LocationInfo file_1 87 4 87 26
  def loc_48 : location_info := LocationInfo file_1 87 11 87 25
  def loc_49 : location_info := LocationInfo file_1 86 2 87 26
  def loc_50 : location_info := LocationInfo file_1 86 6 86 34
  def loc_51 : location_info := LocationInfo file_1 86 6 86 27
  def loc_52 : location_info := LocationInfo file_1 86 6 86 15
  def loc_53 : location_info := LocationInfo file_1 86 6 86 15
  def loc_54 : location_info := LocationInfo file_1 86 7 86 10
  def loc_55 : location_info := LocationInfo file_1 86 18 86 27
  def loc_56 : location_info := LocationInfo file_1 86 18 86 27
  def loc_57 : location_info := LocationInfo file_1 86 19 86 22
  def loc_58 : location_info := LocationInfo file_1 86 30 86 34
  def loc_59 : location_info := LocationInfo file_1 86 30 86 34
  def loc_60 : location_info := LocationInfo file_1 84 4 84 26
  def loc_61 : location_info := LocationInfo file_1 84 11 84 25
  def loc_62 : location_info := LocationInfo file_1 83 2 84 26
  def loc_63 : location_info := LocationInfo file_1 83 6 83 15
  def loc_65 : location_info := LocationInfo file_1 83 7 83 15
  def loc_66 : location_info := LocationInfo file_1 83 7 83 15
  def loc_67 : location_info := LocationInfo file_1 81 14 81 58
  def loc_68 : location_info := LocationInfo file_1 81 14 81 27
  def loc_69 : location_info := LocationInfo file_1 81 14 81 27
  def loc_70 : location_info := LocationInfo file_1 81 28 81 37
  def loc_71 : location_info := LocationInfo file_1 81 28 81 37
  def loc_72 : location_info := LocationInfo file_1 81 29 81 32
  def loc_73 : location_info := LocationInfo file_1 81 39 81 57
  def loc_74 : location_info := LocationInfo file_1 81 47 81 57
  def loc_75 : location_info := LocationInfo file_1 81 47 81 57
  def loc_76 : location_info := LocationInfo file_1 81 48 81 51
  def loc_79 : location_info := LocationInfo file_1 80 23 80 39
  def loc_80 : location_info := LocationInfo file_1 80 24 80 32
  def loc_81 : location_info := LocationInfo file_1 80 24 80 32
  def loc_82 : location_info := LocationInfo file_1 80 36 80 38
  def loc_87 : location_info := LocationInfo file_1 103 2 103 35
  def loc_88 : location_info := LocationInfo file_1 103 9 103 34
  def loc_89 : location_info := LocationInfo file_1 103 9 103 31
  def loc_90 : location_info := LocationInfo file_1 103 9 103 31
  def loc_91 : location_info := LocationInfo file_1 103 32 103 33
  def loc_94 : location_info := LocationInfo file_1 114 2 114 35
  def loc_95 : location_info := LocationInfo file_1 115 2 115 25
  def loc_96 : location_info := LocationInfo file_1 116 2 116 32
  def loc_97 : location_info := LocationInfo file_1 116 2 116 11
  def loc_98 : location_info := LocationInfo file_1 116 3 116 6
  def loc_99 : location_info := LocationInfo file_1 116 14 116 31
  def loc_100 : location_info := LocationInfo file_1 116 14 116 24
  def loc_101 : location_info := LocationInfo file_1 116 14 116 24
  def loc_102 : location_info := LocationInfo file_1 116 15 116 18
  def loc_103 : location_info := LocationInfo file_1 116 27 116 31
  def loc_104 : location_info := LocationInfo file_1 116 27 116 31
  def loc_105 : location_info := LocationInfo file_1 115 2 115 11
  def loc_106 : location_info := LocationInfo file_1 115 3 115 6
  def loc_107 : location_info := LocationInfo file_1 115 14 115 24
  def loc_108 : location_info := LocationInfo file_1 115 14 115 24
  def loc_109 : location_info := LocationInfo file_1 115 15 115 18
  def loc_110 : location_info := LocationInfo file_1 114 2 114 12
  def loc_111 : location_info := LocationInfo file_1 114 3 114 6
  def loc_112 : location_info := LocationInfo file_1 114 15 114 34
  def loc_113 : location_info := LocationInfo file_1 114 30 114 34
  def loc_114 : location_info := LocationInfo file_1 114 30 114 34

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [region]. -/
  def struct_region : struct_layout := {
    sl_members := [
      (some "end", it_layout u64),
      (some "cur", it_layout u64),
      (some "base", it_layout u64)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [copy_alloc_id]. -/
  def impl_copy_alloc_id : function := {
    f_args := [
      ("to", it_layout uintptr_t),
      ("from", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 (CopyAllocId (IntOp uintptr_t) (LocInfoE loc_5 (use{IntOp uintptr_t} (LocInfoE loc_6 ("to")))) (LocInfoE loc_7 (use{PtrOp} (LocInfoE loc_8 ("from"))))))
      ]> ∅
    )
  }

  /- Definition of function [hyp_early_alloc_nr_used_pages]. -/
  def impl_hyp_early_alloc_nr_used_pages (global_mem : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (LocInfoE loc_12 ((LocInfoE loc_13 ((LocInfoE loc_14 (use{IntOp u64} (LocInfoE loc_15 ((LocInfoE loc_16 (global_mem)) at{struct_region} "cur")))) -{IntOp u64, IntOp u64} (LocInfoE loc_17 (use{IntOp u64} (LocInfoE loc_18 ((LocInfoE loc_19 (global_mem)) at{struct_region} "base")))))) >>{IntOp u64, IntOp u64} (LocInfoE loc_20 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_20 (i2v 12 i32))))))
      ]> ∅
    )
  }

  /- Definition of function [hyp_early_alloc_contig]. -/
  def impl_hyp_early_alloc_contig (global_mem global_copy_alloc_id global_memset : loc): function := {
    f_args := [
      ("nr_pages", it_layout u32)
    ],
    f_local_vars := [
      ("size", it_layout u64),
      ("ret", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "size" <-{ IntOp u64 }
          LocInfoE loc_79 (UnOp (CastOp <| IntOp u64) (IntOp u32) (LocInfoE loc_79 ((LocInfoE loc_80 (use{IntOp u32} (LocInfoE loc_81 ("nr_pages")))) <<{IntOp u32, IntOp u32} (LocInfoE loc_82 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_82 (i2v 12 i32))))))) ;
        "ret" <-{ PtrOp }
          LocInfoE loc_67 (Call (LocInfoE loc_69 (global_copy_alloc_id)) [ LocInfoE loc_70 (UnOp (CastOp <| IntOp uintptr_t) (IntOp u64) (LocInfoE loc_70 (use{IntOp u64} (LocInfoE loc_71 ((LocInfoE loc_72 (global_mem)) at{struct_region} "cur"))))) ,
          LocInfoE loc_73 (UnOp (CastOp <| PtrOp) (IntOp u64) (LocInfoE loc_74 (use{IntOp u64} (LocInfoE loc_75 ((LocInfoE loc_76 (global_mem)) at{struct_region} "base"))))) ]) ;
        locinfo: loc_63 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_63 ((UnOp (CastOp <| IntOp u32) (IntOp i32) (i2v 0 i32)) ={IntOp u32, IntOp u32, i32} (LocInfoE loc_65 (use{IntOp u32} (LocInfoE loc_66 ("nr_pages")))))
        then
        locinfo: loc_60 ;
          Goto "#5"
        else
        locinfo: loc_50 ;
          Goto "#6"
      ]> (
      <[ "#1" :=
        locinfo: loc_50 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_50 ((LocInfoE loc_51 ((LocInfoE loc_52 (use{IntOp u64} (LocInfoE loc_53 ((LocInfoE loc_54 (global_mem)) at{struct_region} "end")))) -{IntOp u64, IntOp u64} (LocInfoE loc_55 (use{IntOp u64} (LocInfoE loc_56 ((LocInfoE loc_57 (global_mem)) at{struct_region} "cur")))))) <{IntOp u64, IntOp u64, i32} (LocInfoE loc_58 (use{IntOp u64} (LocInfoE loc_59 ("size")))))
        then
        locinfo: loc_47 ;
          Goto "#3"
        else
        locinfo: loc_27 ;
          Goto "#4"
      ]> (
      <[ "#2" :=
        locinfo: loc_27 ;
        LocInfoE loc_39 ((LocInfoE loc_40 (global_mem)) at{struct_region} "cur") <-{ IntOp u64 }
          LocInfoE loc_41 ((LocInfoE loc_42 (use{IntOp u64} (LocInfoE loc_43 ((LocInfoE loc_44 (global_mem)) at{struct_region} "cur")))) +{IntOp u64, IntOp u64} (LocInfoE loc_45 (use{IntOp u64} (LocInfoE loc_46 ("size"))))) ;
        locinfo: loc_28 ;
        expr: (LocInfoE loc_28 (Call (LocInfoE loc_33 (global_memset)) [ LocInfoE loc_34 (use{PtrOp} (LocInfoE loc_35 ("ret"))) ,
        LocInfoE loc_36 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_36 (i2v 0 i32))) ,
        LocInfoE loc_37 (use{IntOp u64} (LocInfoE loc_38 ("size"))) ])) ;
        locinfo: loc_29 ;
        Return (LocInfoE loc_30 (use{PtrOp} (LocInfoE loc_31 ("ret"))))
      ]> (
      <[ "#3" :=
        locinfo: loc_47 ;
        Return (LocInfoE loc_48 (NULL))
      ]> (
      <[ "#4" :=
        locinfo: loc_27 ;
        Goto "#2"
      ]> (
      <[ "#5" :=
        locinfo: loc_60 ;
        Return (LocInfoE loc_61 (NULL))
      ]> (
      <[ "#6" :=
        locinfo: loc_50 ;
        Goto "#1"
      ]> ∅))))))
    )
  }

  /- Definition of function [hyp_early_alloc_page]. -/
  def impl_hyp_early_alloc_page (global_hyp_early_alloc_contig : loc): function := {
    f_args := [
      ("arg", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_87 ;
        Return (LocInfoE loc_88 (Call (LocInfoE loc_90 (global_hyp_early_alloc_contig)) [ LocInfoE loc_91 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_91 (i2v 1 i32))) ]))
      ]> ∅
    )
  }

  /- Definition of function [hyp_early_alloc_init]. -/
  def impl_hyp_early_alloc_init (global_mem : loc): function := {
    f_args := [
      ("virt", void*),
      ("size", it_layout u64)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_94 ;
        LocInfoE loc_110 ((LocInfoE loc_111 (global_mem)) at{struct_region} "base") <-{ IntOp u64 }
          LocInfoE loc_112 (UnOp (CastOp <| IntOp u64) (PtrOp) (LocInfoE loc_113 (use{PtrOp} (LocInfoE loc_114 ("virt"))))) ;
        locinfo: loc_95 ;
        LocInfoE loc_105 ((LocInfoE loc_106 (global_mem)) at{struct_region} "cur") <-{ IntOp u64 }
          LocInfoE loc_107 (use{IntOp u64} (LocInfoE loc_108 ((LocInfoE loc_109 (global_mem)) at{struct_region} "base"))) ;
        locinfo: loc_96 ;
        LocInfoE loc_97 ((LocInfoE loc_98 (global_mem)) at{struct_region} "end") <-{ IntOp u64 }
          LocInfoE loc_99 ((LocInfoE loc_100 (use{IntOp u64} (LocInfoE loc_101 ((LocInfoE loc_102 (global_mem)) at{struct_region} "base")))) +{IntOp u64, IntOp u64} (LocInfoE loc_103 (use{IntOp u64} (LocInfoE loc_104 ("size"))))) ;
        Return (VOID)
      ]> ∅
    )
  }
end code
end RefinedCExamples.linux.pkvm.early_alloc.generated_code
