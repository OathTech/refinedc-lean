import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.quicksort_solution.generated_code
/- Generated from [tutorial/quicksort_solution.c]. -/
section code
  def file_0 : String := "tutorial/quicksort_solution.c"
  def loc_2 : location_info := LocationInfo file_0 30 2 34 3
  def loc_3 : location_info := LocationInfo file_0 30 27 32 3
  def loc_4 : location_info := LocationInfo file_0 31 4 31 11
  def loc_5 : location_info := LocationInfo file_0 31 4 31 6
  def loc_6 : location_info := LocationInfo file_0 31 5 31 6
  def loc_7 : location_info := LocationInfo file_0 31 5 31 6
  def loc_8 : location_info := LocationInfo file_0 31 9 31 10
  def loc_9 : location_info := LocationInfo file_0 31 9 31 10
  def loc_10 : location_info := LocationInfo file_0 32 9 34 3
  def loc_11 : location_info := LocationInfo file_0 33 4 33 27
  def loc_12 : location_info := LocationInfo file_0 33 4 33 10
  def loc_13 : location_info := LocationInfo file_0 33 4 33 10
  def loc_14 : location_info := LocationInfo file_0 33 11 33 22
  def loc_15 : location_info := LocationInfo file_0 33 12 33 22
  def loc_16 : location_info := LocationInfo file_0 33 12 33 16
  def loc_17 : location_info := LocationInfo file_0 33 12 33 16
  def loc_18 : location_info := LocationInfo file_0 33 14 33 15
  def loc_19 : location_info := LocationInfo file_0 33 14 33 15
  def loc_20 : location_info := LocationInfo file_0 33 24 33 25
  def loc_21 : location_info := LocationInfo file_0 33 24 33 25
  def loc_22 : location_info := LocationInfo file_0 30 5 30 25
  def loc_23 : location_info := LocationInfo file_0 30 5 30 7
  def loc_24 : location_info := LocationInfo file_0 30 5 30 7
  def loc_25 : location_info := LocationInfo file_0 30 6 30 7
  def loc_26 : location_info := LocationInfo file_0 30 6 30 7
  def loc_27 : location_info := LocationInfo file_0 30 11 30 25
  def loc_30 : location_info := LocationInfo file_0 45 2 57 3
  def loc_31 : location_info := LocationInfo file_0 45 27 47 3
  def loc_32 : location_info := LocationInfo file_0 46 4 46 26
  def loc_33 : location_info := LocationInfo file_0 46 11 46 25
  def loc_34 : location_info := LocationInfo file_0 47 9 57 3
  def loc_35 : location_info := LocationInfo file_0 48 4 48 48
  def loc_36 : location_info := LocationInfo file_0 49 4 49 21
  def loc_37 : location_info := LocationInfo file_0 50 4 56 5
  def loc_38 : location_info := LocationInfo file_0 50 27 54 5
  def loc_39 : location_info := LocationInfo file_0 51 6 51 22
  def loc_40 : location_info := LocationInfo file_0 52 6 52 24
  def loc_41 : location_info := LocationInfo file_0 53 6 53 18
  def loc_42 : location_info := LocationInfo file_0 53 13 53 17
  def loc_43 : location_info := LocationInfo file_0 53 13 53 17
  def loc_44 : location_info := LocationInfo file_0 52 6 52 16
  def loc_45 : location_info := LocationInfo file_0 52 6 52 10
  def loc_46 : location_info := LocationInfo file_0 52 6 52 10
  def loc_47 : location_info := LocationInfo file_0 52 19 52 23
  def loc_48 : location_info := LocationInfo file_0 52 19 52 23
  def loc_49 : location_info := LocationInfo file_0 51 6 51 8
  def loc_50 : location_info := LocationInfo file_0 51 7 51 8
  def loc_51 : location_info := LocationInfo file_0 51 7 51 8
  def loc_52 : location_info := LocationInfo file_0 51 11 51 21
  def loc_53 : location_info := LocationInfo file_0 51 11 51 21
  def loc_54 : location_info := LocationInfo file_0 51 11 51 15
  def loc_55 : location_info := LocationInfo file_0 51 11 51 15
  def loc_56 : location_info := LocationInfo file_0 51 13 51 14
  def loc_57 : location_info := LocationInfo file_0 51 13 51 14
  def loc_58 : location_info := LocationInfo file_0 54 11 56 5
  def loc_59 : location_info := LocationInfo file_0 55 6 55 18
  def loc_60 : location_info := LocationInfo file_0 55 13 55 17
  def loc_61 : location_info := LocationInfo file_0 55 13 55 17
  def loc_62 : location_info := LocationInfo file_0 50 7 50 25
  def loc_63 : location_info := LocationInfo file_0 50 7 50 12
  def loc_64 : location_info := LocationInfo file_0 50 7 50 12
  def loc_65 : location_info := LocationInfo file_0 50 16 50 25
  def loc_66 : location_info := LocationInfo file_0 50 16 50 25
  def loc_67 : location_info := LocationInfo file_0 50 16 50 20
  def loc_68 : location_info := LocationInfo file_0 50 16 50 20
  def loc_69 : location_info := LocationInfo file_0 50 18 50 19
  def loc_70 : location_info := LocationInfo file_0 50 18 50 19
  def loc_71 : location_info := LocationInfo file_0 49 18 49 20
  def loc_72 : location_info := LocationInfo file_0 49 18 49 20
  def loc_73 : location_info := LocationInfo file_0 49 19 49 20
  def loc_74 : location_info := LocationInfo file_0 49 19 49 20
  def loc_77 : location_info := LocationInfo file_0 48 18 48 47
  def loc_78 : location_info := LocationInfo file_0 48 18 48 27
  def loc_79 : location_info := LocationInfo file_0 48 18 48 27
  def loc_80 : location_info := LocationInfo file_0 48 28 48 39
  def loc_81 : location_info := LocationInfo file_0 48 29 48 39
  def loc_82 : location_info := LocationInfo file_0 48 29 48 33
  def loc_83 : location_info := LocationInfo file_0 48 29 48 33
  def loc_84 : location_info := LocationInfo file_0 48 31 48 32
  def loc_85 : location_info := LocationInfo file_0 48 31 48 32
  def loc_86 : location_info := LocationInfo file_0 48 41 48 46
  def loc_87 : location_info := LocationInfo file_0 48 41 48 46
  def loc_90 : location_info := LocationInfo file_0 45 5 45 25
  def loc_91 : location_info := LocationInfo file_0 45 5 45 7
  def loc_92 : location_info := LocationInfo file_0 45 5 45 7
  def loc_93 : location_info := LocationInfo file_0 45 6 45 7
  def loc_94 : location_info := LocationInfo file_0 45 6 45 7
  def loc_95 : location_info := LocationInfo file_0 45 11 45 25
  def loc_98 : location_info := LocationInfo file_0 72 2 80 3
  def loc_99 : location_info := LocationInfo file_0 72 27 74 3
  def loc_100 : location_info := LocationInfo file_0 73 4 73 11
  def loc_102 : location_info := LocationInfo file_0 74 9 80 3
  def loc_103 : location_info := LocationInfo file_0 75 4 75 26
  def loc_104 : location_info := LocationInfo file_0 76 4 76 40
  def loc_105 : location_info := LocationInfo file_0 77 4 77 23
  def loc_106 : location_info := LocationInfo file_0 78 4 78 17
  def loc_107 : location_info := LocationInfo file_0 79 4 79 22
  def loc_108 : location_info := LocationInfo file_0 79 4 79 10
  def loc_109 : location_info := LocationInfo file_0 79 4 79 10
  def loc_110 : location_info := LocationInfo file_0 79 11 79 12
  def loc_111 : location_info := LocationInfo file_0 79 11 79 12
  def loc_112 : location_info := LocationInfo file_0 79 14 79 20
  def loc_113 : location_info := LocationInfo file_0 79 14 79 20
  def loc_114 : location_info := LocationInfo file_0 78 4 78 13
  def loc_115 : location_info := LocationInfo file_0 78 4 78 13
  def loc_116 : location_info := LocationInfo file_0 78 14 78 15
  def loc_117 : location_info := LocationInfo file_0 78 14 78 15
  def loc_118 : location_info := LocationInfo file_0 77 4 77 13
  def loc_119 : location_info := LocationInfo file_0 77 4 77 13
  def loc_120 : location_info := LocationInfo file_0 77 14 77 21
  def loc_121 : location_info := LocationInfo file_0 77 15 77 21
  def loc_122 : location_info := LocationInfo file_0 76 20 76 39
  def loc_123 : location_info := LocationInfo file_0 76 20 76 29
  def loc_124 : location_info := LocationInfo file_0 76 20 76 29
  def loc_125 : location_info := LocationInfo file_0 76 30 76 31
  def loc_126 : location_info := LocationInfo file_0 76 30 76 31
  def loc_127 : location_info := LocationInfo file_0 76 33 76 38
  def loc_128 : location_info := LocationInfo file_0 76 33 76 38
  def loc_131 : location_info := LocationInfo file_0 75 16 75 25
  def loc_132 : location_info := LocationInfo file_0 75 16 75 25
  def loc_133 : location_info := LocationInfo file_0 75 16 75 20
  def loc_134 : location_info := LocationInfo file_0 75 16 75 20
  def loc_135 : location_info := LocationInfo file_0 75 18 75 19
  def loc_136 : location_info := LocationInfo file_0 75 18 75 19
  def loc_139 : location_info := LocationInfo file_0 72 5 72 25
  def loc_140 : location_info := LocationInfo file_0 72 5 72 7
  def loc_141 : location_info := LocationInfo file_0 72 5 72 7
  def loc_142 : location_info := LocationInfo file_0 72 6 72 7
  def loc_143 : location_info := LocationInfo file_0 72 6 72 7
  def loc_144 : location_info := LocationInfo file_0 72 11 72 25

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [list_node]. -/
  def struct_list_node : struct_layout := {
    sl_members := [
      (some "val", it_layout i32),
      (none, Layout 4 0),
      (some "next", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [append]. -/
  def impl_append (global_append : loc): function := {
    f_args := [
      ("l", void*),
      ("k", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_22 ;
        if{IntOp i32, none}: LocInfoE loc_22 ((LocInfoE loc_23 (use{PtrOp} (LocInfoE loc_25 (!{PtrOp} (LocInfoE loc_26 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_27 (NULL)))
        then
        locinfo: loc_4 ;
          Goto "#1"
        else
        locinfo: loc_11 ;
          Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_4 ;
        LocInfoE loc_6 (!{PtrOp} (LocInfoE loc_7 ("l"))) <-{ PtrOp }
          LocInfoE loc_8 (use{PtrOp} (LocInfoE loc_9 ("k"))) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        locinfo: loc_11 ;
        expr: (LocInfoE loc_11 (Call (LocInfoE loc_13 (global_append)) [ LocInfoE loc_14 (&(LocInfoE loc_15 ((LocInfoE loc_16 (!{PtrOp} (LocInfoE loc_18 (!{PtrOp} (LocInfoE loc_19 ("l")))))) at{struct_list_node} "next"))) ,
        LocInfoE loc_20 (use{PtrOp} (LocInfoE loc_21 ("k"))) ])) ;
        Return (VOID)
      ]> ∅))
    )
  }

  /- Definition of function [partition]. -/
  def impl_partition (global_partition : loc): function := {
    f_args := [
      ("l", void*),
      ("pivot", it_layout i32)
    ],
    f_local_vars := [
      ("rest", void*),
      ("head", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_90 ;
        if{IntOp i32, none}: LocInfoE loc_90 ((LocInfoE loc_91 (use{PtrOp} (LocInfoE loc_93 (!{PtrOp} (LocInfoE loc_94 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_95 (NULL)))
        then
        locinfo: loc_32 ;
          Goto "#1"
        else
        Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_32 ;
        Return (LocInfoE loc_33 (NULL))
      ]> (
      <[ "#2" :=
        "rest" <-{ PtrOp }
          LocInfoE loc_77 (Call (LocInfoE loc_79 (global_partition)) [ LocInfoE loc_80 (&(LocInfoE loc_81 ((LocInfoE loc_82 (!{PtrOp} (LocInfoE loc_84 (!{PtrOp} (LocInfoE loc_85 ("l")))))) at{struct_list_node} "next"))) ,
          LocInfoE loc_86 (use{IntOp i32} (LocInfoE loc_87 ("pivot"))) ]) ;
        "head" <-{ PtrOp }
          LocInfoE loc_71 (use{PtrOp} (LocInfoE loc_73 (!{PtrOp} (LocInfoE loc_74 ("l"))))) ;
        locinfo: loc_62 ;
        if{IntOp i32, none}: LocInfoE loc_62 ((LocInfoE loc_63 (use{IntOp i32} (LocInfoE loc_64 ("pivot")))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_65 (use{IntOp i32} (LocInfoE loc_66 ((LocInfoE loc_67 (!{PtrOp} (LocInfoE loc_69 (!{PtrOp} (LocInfoE loc_70 ("l")))))) at{struct_list_node} "val")))))
        then
        locinfo: loc_39 ;
          Goto "#3"
        else
        locinfo: loc_59 ;
          Goto "#4"
      ]> (
      <[ "#3" :=
        locinfo: loc_39 ;
        LocInfoE loc_50 (!{PtrOp} (LocInfoE loc_51 ("l"))) <-{ PtrOp }
          LocInfoE loc_52 (use{PtrOp} (LocInfoE loc_53 ((LocInfoE loc_54 (!{PtrOp} (LocInfoE loc_56 (!{PtrOp} (LocInfoE loc_57 ("l")))))) at{struct_list_node} "next"))) ;
        locinfo: loc_40 ;
        LocInfoE loc_44 ((LocInfoE loc_45 (!{PtrOp} (LocInfoE loc_46 ("head")))) at{struct_list_node} "next") <-{ PtrOp }
          LocInfoE loc_47 (use{PtrOp} (LocInfoE loc_48 ("rest"))) ;
        locinfo: loc_41 ;
        Return (LocInfoE loc_42 (use{PtrOp} (LocInfoE loc_43 ("head"))))
      ]> (
      <[ "#4" :=
        locinfo: loc_59 ;
        Return (LocInfoE loc_60 (use{PtrOp} (LocInfoE loc_61 ("rest"))))
      ]> ∅))))
    )
  }

  /- Definition of function [quicksort]. -/
  def impl_quicksort (global_append global_partition global_quicksort : loc): function := {
    f_args := [
      ("l", void*)
    ],
    f_local_vars := [
      ("pivot", it_layout i32),
      ("higher", void*)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_139 ;
        if{IntOp i32, none}: LocInfoE loc_139 ((LocInfoE loc_140 (use{PtrOp} (LocInfoE loc_142 (!{PtrOp} (LocInfoE loc_143 ("l")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_144 (NULL)))
        then
        locinfo: loc_100 ;
          Goto "#1"
        else
        Goto "#2"
      ]> (
      <[ "#1" :=
        locinfo: loc_100 ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        "pivot" <-{ IntOp i32 }
          LocInfoE loc_131 (use{IntOp i32} (LocInfoE loc_132 ((LocInfoE loc_133 (!{PtrOp} (LocInfoE loc_135 (!{PtrOp} (LocInfoE loc_136 ("l")))))) at{struct_list_node} "val"))) ;
        "higher" <-{ PtrOp }
          LocInfoE loc_122 (Call (LocInfoE loc_124 (global_partition)) [ LocInfoE loc_125 (use{PtrOp} (LocInfoE loc_126 ("l"))) ,
          LocInfoE loc_127 (use{IntOp i32} (LocInfoE loc_128 ("pivot"))) ]) ;
        locinfo: loc_105 ;
        expr: (LocInfoE loc_105 (Call (LocInfoE loc_119 (global_quicksort)) [ LocInfoE loc_120 (&(LocInfoE loc_121 ("higher"))) ])) ;
        locinfo: loc_106 ;
        expr: (LocInfoE loc_106 (Call (LocInfoE loc_115 (global_quicksort)) [ LocInfoE loc_116 (use{PtrOp} (LocInfoE loc_117 ("l"))) ])) ;
        locinfo: loc_107 ;
        expr: (LocInfoE loc_107 (Call (LocInfoE loc_109 (global_append)) [ LocInfoE loc_110 (use{PtrOp} (LocInfoE loc_111 ("l"))) ,
        LocInfoE loc_112 (use{PtrOp} (LocInfoE loc_113 ("higher"))) ])) ;
        Return (VOID)
      ]> ∅))
    )
  }
end code
end RefinedCExamples.tutorial.quicksort_solution.generated_code
