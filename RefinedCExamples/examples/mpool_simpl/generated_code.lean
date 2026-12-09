import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.mpool_simpl.generated_code
/- Generated from [examples/mpool_simpl.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "examples/mpool_simpl.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 25 4 25 29
  def loc_12 : location_info := LocationInfo file_1 25 4 25 17
  def loc_13 : location_info := LocationInfo file_1 25 4 25 5
  def loc_14 : location_info := LocationInfo file_1 25 4 25 5
  def loc_15 : location_info := LocationInfo file_1 25 20 25 28
  def loc_16 : location_info := LocationInfo file_1 25 27 25 28
  def loc_19 : location_info := LocationInfo file_1 33 4 35 5
  def loc_20 : location_info := LocationInfo file_1 36 4 36 46
  def loc_21 : location_info := LocationInfo file_1 37 4 37 32
  def loc_22 : location_info := LocationInfo file_1 38 4 38 17
  def loc_23 : location_info := LocationInfo file_1 38 11 38 16
  def loc_24 : location_info := LocationInfo file_1 38 11 38 16
  def loc_25 : location_info := LocationInfo file_1 37 4 37 17
  def loc_26 : location_info := LocationInfo file_1 37 4 37 5
  def loc_27 : location_info := LocationInfo file_1 37 4 37 5
  def loc_28 : location_info := LocationInfo file_1 37 20 37 31
  def loc_29 : location_info := LocationInfo file_1 37 20 37 31
  def loc_30 : location_info := LocationInfo file_1 37 20 37 25
  def loc_31 : location_info := LocationInfo file_1 37 20 37 25
  def loc_32 : location_info := LocationInfo file_1 36 32 36 45
  def loc_33 : location_info := LocationInfo file_1 36 32 36 45
  def loc_34 : location_info := LocationInfo file_1 36 32 36 33
  def loc_35 : location_info := LocationInfo file_1 36 32 36 33
  def loc_38 : location_info := LocationInfo file_1 33 35 35 5
  def loc_39 : location_info := LocationInfo file_1 34 8 34 24
  def loc_40 : location_info := LocationInfo file_1 34 15 34 23
  def loc_41 : location_info := LocationInfo file_1 34 22 34 23
  def loc_42 : location_info := LocationInfo file_1 33 4 35 5
  def loc_43 : location_info := LocationInfo file_1 33 8 33 33
  def loc_44 : location_info := LocationInfo file_1 33 8 33 21
  def loc_45 : location_info := LocationInfo file_1 33 8 33 21
  def loc_46 : location_info := LocationInfo file_1 33 8 33 9
  def loc_47 : location_info := LocationInfo file_1 33 8 33 9
  def loc_48 : location_info := LocationInfo file_1 33 25 33 33
  def loc_49 : location_info := LocationInfo file_1 33 32 33 33
  def loc_52 : location_info := LocationInfo file_1 46 4 46 32
  def loc_53 : location_info := LocationInfo file_1 52 4 52 28
  def loc_54 : location_info := LocationInfo file_1 55 4 55 22
  def loc_55 : location_info := LocationInfo file_1 55 4 55 17
  def loc_56 : location_info := LocationInfo file_1 55 4 55 5
  def loc_57 : location_info := LocationInfo file_1 55 4 55 5
  def loc_58 : location_info := LocationInfo file_1 55 20 55 21
  def loc_59 : location_info := LocationInfo file_1 55 20 55 21
  def loc_60 : location_info := LocationInfo file_1 52 4 52 11
  def loc_61 : location_info := LocationInfo file_1 52 4 52 5
  def loc_62 : location_info := LocationInfo file_1 52 4 52 5
  def loc_63 : location_info := LocationInfo file_1 52 14 52 27
  def loc_64 : location_info := LocationInfo file_1 52 14 52 27
  def loc_65 : location_info := LocationInfo file_1 52 14 52 15
  def loc_66 : location_info := LocationInfo file_1 52 14 52 15
  def loc_67 : location_info := LocationInfo file_1 46 28 46 31
  def loc_68 : location_info := LocationInfo file_1 46 28 46 31
  def loc_73 : location_info := LocationInfo file_1 64 4 64 19
  def loc_74 : location_info := LocationInfo file_1 65 4 65 19
  def loc_75 : location_info := LocationInfo file_1 66 4 66 19
  def loc_76 : location_info := LocationInfo file_1 67 4 67 23
  def loc_77 : location_info := LocationInfo file_1 68 4 68 23
  def loc_78 : location_info := LocationInfo file_1 69 4 69 23
  def loc_79 : location_info := LocationInfo file_1 70 4 70 27
  def loc_80 : location_info := LocationInfo file_1 71 4 71 23
  def loc_81 : location_info := LocationInfo file_1 72 4 72 27
  def loc_82 : location_info := LocationInfo file_1 72 11 72 25
  def loc_83 : location_info := LocationInfo file_1 72 11 72 13
  def loc_84 : location_info := LocationInfo file_1 72 11 72 13
  def loc_85 : location_info := LocationInfo file_1 72 17 72 25
  def loc_86 : location_info := LocationInfo file_1 72 24 72 25
  def loc_87 : location_info := LocationInfo file_1 71 4 71 6
  def loc_88 : location_info := LocationInfo file_1 71 9 71 22
  def loc_89 : location_info := LocationInfo file_1 71 9 71 18
  def loc_90 : location_info := LocationInfo file_1 71 9 71 18
  def loc_91 : location_info := LocationInfo file_1 71 19 71 21
  def loc_92 : location_info := LocationInfo file_1 71 20 71 21
  def loc_93 : location_info := LocationInfo file_1 70 11 70 25
  def loc_94 : location_info := LocationInfo file_1 70 11 70 13
  def loc_95 : location_info := LocationInfo file_1 70 11 70 13
  def loc_96 : location_info := LocationInfo file_1 70 17 70 25
  def loc_97 : location_info := LocationInfo file_1 70 24 70 25
  def loc_98 : location_info := LocationInfo file_1 69 4 69 6
  def loc_99 : location_info := LocationInfo file_1 69 9 69 22
  def loc_100 : location_info := LocationInfo file_1 69 9 69 18
  def loc_101 : location_info := LocationInfo file_1 69 9 69 18
  def loc_102 : location_info := LocationInfo file_1 69 19 69 21
  def loc_103 : location_info := LocationInfo file_1 69 20 69 21
  def loc_104 : location_info := LocationInfo file_1 68 4 68 13
  def loc_105 : location_info := LocationInfo file_1 68 4 68 13
  def loc_106 : location_info := LocationInfo file_1 68 14 68 16
  def loc_107 : location_info := LocationInfo file_1 68 15 68 16
  def loc_108 : location_info := LocationInfo file_1 68 18 68 21
  def loc_109 : location_info := LocationInfo file_1 68 19 68 21
  def loc_110 : location_info := LocationInfo file_1 67 4 67 13
  def loc_111 : location_info := LocationInfo file_1 67 4 67 13
  def loc_112 : location_info := LocationInfo file_1 67 14 67 16
  def loc_113 : location_info := LocationInfo file_1 67 15 67 16
  def loc_114 : location_info := LocationInfo file_1 67 18 67 21
  def loc_115 : location_info := LocationInfo file_1 67 19 67 21
  def loc_116 : location_info := LocationInfo file_1 66 4 66 14
  def loc_117 : location_info := LocationInfo file_1 66 4 66 14
  def loc_118 : location_info := LocationInfo file_1 66 15 66 17
  def loc_119 : location_info := LocationInfo file_1 66 16 66 17

  /- Definition of struct [mpool_entry]. -/
  def struct_mpool_entry : struct_layout := {
    sl_members := [
      (some "next", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [mpool]. -/
  def struct_mpool : struct_layout := {
    sl_members := [
      (some "entry_list", void*)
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

  /- Definition of function [mpool_init]. -/
  def impl_mpool_init : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        LocInfoE loc_12 ((LocInfoE loc_13 (!{PtrOp} (LocInfoE loc_14 ("p")))) at{struct_mpool} "entry_list") <-{ PtrOp }
          LocInfoE loc_16 (NULL) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [mpool_get]. -/
  def impl_mpool_get : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
      ("entry", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_43 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_43 ((LocInfoE loc_44 (use{PtrOp} (LocInfoE loc_45 ((LocInfoE loc_46 (!{PtrOp} (LocInfoE loc_47 ("p")))) at{struct_mpool} "entry_list")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_49 (NULL)))
        then
        locinfo: loc_39 ;
          Goto "#2"
        else
        Goto "#3"
      ]> (
      <[ "#1" :=
        "entry" <-{ PtrOp }
          LocInfoE loc_32 (use{PtrOp} (LocInfoE loc_33 ((LocInfoE loc_34 (!{PtrOp} (LocInfoE loc_35 ("p")))) at{struct_mpool} "entry_list"))) ;
        locinfo: loc_21 ;
        LocInfoE loc_25 ((LocInfoE loc_26 (!{PtrOp} (LocInfoE loc_27 ("p")))) at{struct_mpool} "entry_list") <-{ PtrOp }
          LocInfoE loc_28 (use{PtrOp} (LocInfoE loc_29 ((LocInfoE loc_30 (!{PtrOp} (LocInfoE loc_31 ("entry")))) at{struct_mpool_entry} "next"))) ;
        locinfo: loc_22 ;
        Return (LocInfoE loc_23 (use{PtrOp} (LocInfoE loc_24 ("entry"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_39 ;
        Return (LocInfoE loc_41 (NULL))
      ]> (
      <[ "#3" :=
        Goto "#1"
      ]> ∅)))
    )
  }

  /- Definition of function [mpool_put]. -/
  def impl_mpool_put : function := {
    f_args := [
      ("p", void*),
      ("ptr", void*)
    ],
    f_local_vars := [
      ("e", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "e" <-{ PtrOp }
          LocInfoE loc_67 (UnOp (CastOp <| PtrOp) (PtrOp) (LocInfoE loc_67 (use{PtrOp} (LocInfoE loc_68 ("ptr"))))) ;
        locinfo: loc_53 ;
        LocInfoE loc_60 ((LocInfoE loc_61 (!{PtrOp} (LocInfoE loc_62 ("e")))) at{struct_mpool_entry} "next") <-{ PtrOp }
          LocInfoE loc_63 (use{PtrOp} (LocInfoE loc_64 ((LocInfoE loc_65 (!{PtrOp} (LocInfoE loc_66 ("p")))) at{struct_mpool} "entry_list"))) ;
        locinfo: loc_54 ;
        LocInfoE loc_55 ((LocInfoE loc_56 (!{PtrOp} (LocInfoE loc_57 ("p")))) at{struct_mpool} "entry_list") <-{ PtrOp }
          LocInfoE loc_58 (use{PtrOp} (LocInfoE loc_59 ("e"))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [main]. -/
  def impl_main (global_e1 global_e2 global_mpool_get global_mpool_init global_mpool_put : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("p1", void*),
      ("p2", void*),
      ("p", layout_of struct_mpool)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_75 ;
        expr: (LocInfoE loc_75 (Call (LocInfoE loc_117 (global_mpool_init)) [ LocInfoE loc_118 (&(LocInfoE loc_119 ("p"))) ])) ;
        locinfo: loc_76 ;
        expr: (LocInfoE loc_76 (Call (LocInfoE loc_111 (global_mpool_put)) [ LocInfoE loc_112 (&(LocInfoE loc_113 ("p"))) ,
        LocInfoE loc_114 (&(LocInfoE loc_115 (global_e1))) ])) ;
        locinfo: loc_77 ;
        expr: (LocInfoE loc_77 (Call (LocInfoE loc_105 (global_mpool_put)) [ LocInfoE loc_106 (&(LocInfoE loc_107 ("p"))) ,
        LocInfoE loc_108 (&(LocInfoE loc_109 (global_e2))) ])) ;
        locinfo: loc_78 ;
        LocInfoE loc_98 ("p1") <-{ PtrOp }
          LocInfoE loc_99 (Call (LocInfoE loc_101 (global_mpool_get)) [ LocInfoE loc_102 (&(LocInfoE loc_103 ("p"))) ]) ;
        locinfo: loc_79 ;
        assert{IntOp i32}: (LocInfoE loc_93 ((LocInfoE loc_94 (use{PtrOp} (LocInfoE loc_95 ("p1")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_97 (NULL)))) ;
        locinfo: loc_80 ;
        LocInfoE loc_87 ("p2") <-{ PtrOp }
          LocInfoE loc_88 (Call (LocInfoE loc_90 (global_mpool_get)) [ LocInfoE loc_91 (&(LocInfoE loc_92 ("p"))) ]) ;
        locinfo: loc_81 ;
        assert{IntOp i32}: (LocInfoE loc_82 ((LocInfoE loc_83 (use{PtrOp} (LocInfoE loc_84 ("p2")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_86 (NULL)))) ;
        Return (i2v 0 i32)
      ]> ∅
    )
  }
end code
end RefinedCExamples.examples.mpool_simpl.generated_code
