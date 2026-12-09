import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_code
/- Generated from [linux/casestudies/page_alloc_find_buddy.c]. -/
/- The source is under GPL-2.0 terms (Linux-derived; upstream RefinedC's linux/ folder): see RefinedCExamples/linux/LICENSE.md and docs/licenses/GPL-2.0.txt. -/
section code
  def file_0 : String := "linux/casestudies/page_alloc_find_buddy.c"
  def file_1 : String := "include/refinedc.h"
  def loc_2 : location_info := LocationInfo file_1 66 2 66 47
  def loc_3 : location_info := LocationInfo file_1 66 9 66 46
  def loc_4 : location_info := LocationInfo file_1 66 9 66 32
  def loc_5 : location_info := LocationInfo file_1 66 33 66 37
  def loc_6 : location_info := LocationInfo file_1 66 33 66 37
  def loc_7 : location_info := LocationInfo file_1 66 39 66 45
  def loc_8 : location_info := LocationInfo file_1 66 39 66 45
  def loc_11 : location_info := LocationInfo file_0 80 1 80 62
  def loc_12 : location_info := LocationInfo file_0 80 8 80 61
  def loc_13 : location_info := LocationInfo file_0 80 17 80 60
  def loc_14 : location_info := LocationInfo file_0 80 18 80 37
  def loc_15 : location_info := LocationInfo file_0 80 31 80 37
  def loc_16 : location_info := LocationInfo file_0 80 31 80 37
  def loc_17 : location_info := LocationInfo file_0 80 40 80 59
  def loc_18 : location_info := LocationInfo file_0 80 40 80 59
  def loc_21 : location_info := LocationInfo file_0 85 1 85 52
  def loc_22 : location_info := LocationInfo file_0 85 8 85 51
  def loc_23 : location_info := LocationInfo file_0 85 9 85 28
  def loc_24 : location_info := LocationInfo file_0 85 22 85 28
  def loc_25 : location_info := LocationInfo file_0 85 22 85 28
  def loc_26 : location_info := LocationInfo file_0 85 31 85 50
  def loc_27 : location_info := LocationInfo file_0 85 31 85 50
  def loc_30 : location_info := LocationInfo file_0 192 1 192 22
  def loc_31 : location_info := LocationInfo file_0 192 22 192 30
  def loc_32 : location_info := LocationInfo file_0 193 1 193 109
  def loc_33 : location_info := LocationInfo file_0 195 1 195 25
  def loc_34 : location_info := LocationInfo file_0 196 1 197 24
  def loc_35 : location_info := LocationInfo file_0 199 1 199 62
  def loc_36 : location_info := LocationInfo file_0 199 8 199 61
  def loc_37 : location_info := LocationInfo file_0 199 9 199 43
  def loc_38 : location_info := LocationInfo file_0 199 29 199 42
  def loc_39 : location_info := LocationInfo file_0 199 29 199 42
  def loc_40 : location_info := LocationInfo file_0 199 46 199 60
  def loc_41 : location_info := LocationInfo file_0 199 47 199 53
  def loc_42 : location_info := LocationInfo file_0 199 47 199 53
  def loc_43 : location_info := LocationInfo file_0 199 57 199 59
  def loc_44 : location_info := LocationInfo file_0 197 2 197 24
  def loc_45 : location_info := LocationInfo file_0 197 9 197 23
  def loc_46 : location_info := LocationInfo file_0 196 1 197 24
  def loc_47 : location_info := LocationInfo file_0 196 5 196 56
  def loc_48 : location_info := LocationInfo file_0 196 5 196 29
  def loc_49 : location_info := LocationInfo file_0 196 5 196 9
  def loc_50 : location_info := LocationInfo file_0 196 5 196 9
  def loc_51 : location_info := LocationInfo file_0 196 12 196 29
  def loc_52 : location_info := LocationInfo file_0 196 12 196 29
  def loc_53 : location_info := LocationInfo file_0 196 12 196 16
  def loc_54 : location_info := LocationInfo file_0 196 12 196 16
  def loc_55 : location_info := LocationInfo file_0 196 33 196 56
  def loc_56 : location_info := LocationInfo file_0 196 33 196 37
  def loc_57 : location_info := LocationInfo file_0 196 33 196 37
  def loc_58 : location_info := LocationInfo file_0 196 41 196 56
  def loc_59 : location_info := LocationInfo file_0 196 41 196 56
  def loc_60 : location_info := LocationInfo file_0 196 41 196 45
  def loc_61 : location_info := LocationInfo file_0 196 41 196 45
  def loc_62 : location_info := LocationInfo file_0 195 1 195 5
  def loc_63 : location_info := LocationInfo file_0 195 1 195 25
  def loc_64 : location_info := LocationInfo file_0 195 1 195 25
  def loc_65 : location_info := LocationInfo file_0 195 1 195 5
  def loc_66 : location_info := LocationInfo file_0 195 9 195 24
  def loc_67 : location_info := LocationInfo file_0 195 10 195 14
  def loc_68 : location_info := LocationInfo file_0 195 18 195 23
  def loc_69 : location_info := LocationInfo file_0 195 18 195 23
  def loc_70 : location_info := LocationInfo file_0 193 20 193 108
  def loc_71 : location_info := LocationInfo file_0 193 34 193 107
  def loc_72 : location_info := LocationInfo file_0 193 35 193 100
  def loc_73 : location_info := LocationInfo file_0 193 38 193 60
  def loc_74 : location_info := LocationInfo file_0 193 57 193 60
  def loc_75 : location_info := LocationInfo file_0 193 57 193 60
  def loc_76 : location_info := LocationInfo file_0 193 63 193 97
  def loc_77 : location_info := LocationInfo file_0 193 83 193 96
  def loc_78 : location_info := LocationInfo file_0 193 83 193 96
  def loc_79 : location_info := LocationInfo file_0 193 104 193 106
  def loc_82 : location_info := LocationInfo file_0 192 1 192 21
  def loc_83 : location_info := LocationInfo file_0 192 2 192 21
  def loc_84 : location_info := LocationInfo file_0 192 3 192 7
  def loc_85 : location_info := LocationInfo file_0 192 3 192 7

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [hyp_page]. -/
  def struct_hyp_page : struct_layout := {
    sl_members := [
      (some "refcount", it_layout u16),
      (some "order", it_layout u16)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [hyp_pool]. -/
  def struct_hyp_pool : struct_layout := {
    sl_members := [
      (some "range_start", it_layout u64),
      (some "range_end", it_layout u64),
      (some "max_order", it_layout u16),
      (none, Layout 6 0)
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

  /- Definition of function [hyp_phys_to_virt]. -/
  def impl_hyp_phys_to_virt (global_hyp_physvirt_offset : loc): function := {
    f_args := [
      ("phys", it_layout u64)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (LocInfoE loc_12 (UnOp (CastOp <| PtrOp) (IntOp u64) (LocInfoE loc_13 ((LocInfoE loc_14 (UnOp (CastOp <| IntOp u64) (IntOp u64) (LocInfoE loc_15 (use{IntOp u64} (LocInfoE loc_16 ("phys")))))) -{IntOp u64, IntOp u64} (LocInfoE loc_17 (UnOp (CastOp <| IntOp u64) (IntOp i64) (LocInfoE loc_17 (use{IntOp i64} (LocInfoE loc_18 (global_hyp_physvirt_offset))))))))))
      ]> ∅
    )
  }

  /- Definition of function [hyp_virt_to_phys]. -/
  def impl_hyp_virt_to_phys (global_hyp_physvirt_offset : loc): function := {
    f_args := [
      ("addr", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_21 ;
        Return (LocInfoE loc_22 ((LocInfoE loc_23 (UnOp (CastOp <| IntOp u64) (PtrOp) (LocInfoE loc_24 (use{PtrOp} (LocInfoE loc_25 ("addr")))))) +{IntOp u64, IntOp u64} (LocInfoE loc_26 (UnOp (CastOp <| IntOp u64) (IntOp i64) (LocInfoE loc_26 (use{IntOp i64} (LocInfoE loc_27 (global_hyp_physvirt_offset))))))))
      ]> ∅
    )
  }

  /- Definition of function [__find_buddy]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def impl___find_buddy (global___hyp_vmemmap : loc): function := {
    f_args := [
      ("pool", void*),
      ("p", void*),
      ("order", it_layout u32)
    ],
    f_local_vars := [
      ("addr", it_layout u64)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_30 ;
        expr: (LocInfoE loc_82 (&(LocInfoE loc_83 ((LocInfoE loc_84 (!{PtrOp} (LocInfoE loc_85 ("pool")))) at{struct_hyp_pool} "range_start")))) ;
        "addr" <-{ IntOp u64 }
          LocInfoE loc_70 (UnOp (CastOp <| IntOp u64) (IntOp ptrdiff_t) (LocInfoE loc_71 ((LocInfoE loc_72 ((LocInfoE loc_73 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_74 (use{PtrOp} (LocInfoE loc_75 ("p")))))) sub_ptr{layout_of struct_hyp_page, PtrOp, PtrOp} (LocInfoE loc_76 (UnOp (CastOp <| PtrOp) (IntOp u64) (LocInfoE loc_77 (use{IntOp u64} (LocInfoE loc_78 (global___hyp_vmemmap)))))))) <<{IntOp ptrdiff_t, IntOp ptrdiff_t} (LocInfoE loc_79 (UnOp (CastOp <| IntOp ptrdiff_t) (IntOp i32) (LocInfoE loc_79 (i2v 12 i32))))))) ;
        locinfo: loc_33 ;
        LocInfoE loc_62 ("addr") <-{ IntOp u64 }
          LocInfoE loc_63 ((LocInfoE loc_64 (use{IntOp u64} (LocInfoE loc_65 ("addr")))) ^{IntOp u64, IntOp u64} (LocInfoE loc_66 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_66 ((LocInfoE loc_67 (i2v 4096 i32)) <<{IntOp i32, IntOp i32} (LocInfoE loc_68 (UnOp (CastOp <| IntOp i32) (IntOp u32) (LocInfoE loc_68 (use{IntOp u32} (LocInfoE loc_69 ("order"))))))))))) ;
        locinfo: loc_47 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_47 ((LocInfoE loc_48 ((LocInfoE loc_49 (use{IntOp u64} (LocInfoE loc_50 ("addr")))) <{IntOp u64, IntOp u64, i32} (LocInfoE loc_51 (use{IntOp u64} (LocInfoE loc_52 ((LocInfoE loc_53 (!{PtrOp} (LocInfoE loc_54 ("pool")))) at{struct_hyp_pool} "range_start")))))) ||{IntOp i32, IntOp i32, i32} (LocInfoE loc_55 ((LocInfoE loc_56 (use{IntOp u64} (LocInfoE loc_57 ("addr")))) ≥{IntOp u64, IntOp u64, i32} (LocInfoE loc_58 (use{IntOp u64} (LocInfoE loc_59 ((LocInfoE loc_60 (!{PtrOp} (LocInfoE loc_61 ("pool")))) at{struct_hyp_pool} "range_end")))))))
        then
        locinfo: loc_44 ;
          Goto "#2"
        else
        locinfo: loc_35 ;
          Goto "#3"
      ]> (
      <[ "#1" :=
        locinfo: loc_35 ;
        Return (LocInfoE loc_36 ((LocInfoE loc_37 (UnOp (CastOp <| PtrOp) (IntOp u64) (LocInfoE loc_38 (use{IntOp u64} (LocInfoE loc_39 (global___hyp_vmemmap)))))) at_offset{layout_of struct_hyp_page, PtrOp, IntOp u64} (LocInfoE loc_40 ((LocInfoE loc_41 (use{IntOp u64} (LocInfoE loc_42 ("addr")))) >>{IntOp u64, IntOp u64} (LocInfoE loc_43 (UnOp (CastOp <| IntOp u64) (IntOp i32) (LocInfoE loc_43 (i2v 12 i32))))))))
      ]> (
      <[ "#2" :=
        locinfo: loc_44 ;
        Return (LocInfoE loc_45 (NULL))
      ]> (
      <[ "#3" :=
        locinfo: loc_35 ;
        Goto "#1"
      ]> ∅)))
    )
  }
end code
end RefinedCExamples.linux.casestudies.page_alloc_find_buddy.generated_code
