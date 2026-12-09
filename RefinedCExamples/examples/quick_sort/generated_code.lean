import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.examples.quick_sort.generated_code
/- Generated from [examples/quick_sort.c]. -/
section code
  def file_0 : String := "examples/quick_sort.c"
  def loc_2 : location_info := LocationInfo file_0 45 2 45 13
  def loc_3 : location_info := LocationInfo file_0 46 2 46 13
  def loc_4 : location_info := LocationInfo file_0 47 2 47 19
  def loc_5 : location_info := LocationInfo file_0 51 2 68 3
  def loc_6 : location_info := LocationInfo file_0 70 2 70 15
  def loc_7 : location_info := LocationInfo file_0 71 2 71 11
  def loc_8 : location_info := LocationInfo file_0 71 9 71 10
  def loc_9 : location_info := LocationInfo file_0 71 9 71 10
  def loc_10 : location_info := LocationInfo file_0 70 2 70 8
  def loc_11 : location_info := LocationInfo file_0 70 2 70 8
  def loc_12 : location_info := LocationInfo file_0 70 2 70 5
  def loc_13 : location_info := LocationInfo file_0 70 2 70 5
  def loc_14 : location_info := LocationInfo file_0 70 6 70 7
  def loc_15 : location_info := LocationInfo file_0 70 6 70 7
  def loc_16 : location_info := LocationInfo file_0 70 11 70 14
  def loc_17 : location_info := LocationInfo file_0 70 11 70 14
  def loc_18 : location_info := LocationInfo file_0 52 2 68 3
  def loc_19 : location_info := LocationInfo file_0 55 4 58 5
  def loc_20 : location_info := LocationInfo file_0 59 4 59 20
  def loc_21 : location_info := LocationInfo file_0 63 4 66 5
  def loc_22 : location_info := LocationInfo file_0 67 4 67 20
  def loc_23 : location_info := LocationInfo file_0 67 4 67 10
  def loc_24 : location_info := LocationInfo file_0 67 4 67 10
  def loc_25 : location_info := LocationInfo file_0 67 4 67 7
  def loc_26 : location_info := LocationInfo file_0 67 4 67 7
  def loc_27 : location_info := LocationInfo file_0 67 8 67 9
  def loc_28 : location_info := LocationInfo file_0 67 8 67 9
  def loc_29 : location_info := LocationInfo file_0 67 13 67 19
  def loc_30 : location_info := LocationInfo file_0 67 13 67 19
  def loc_31 : location_info := LocationInfo file_0 67 13 67 19
  def loc_32 : location_info := LocationInfo file_0 67 13 67 16
  def loc_33 : location_info := LocationInfo file_0 67 13 67 16
  def loc_34 : location_info := LocationInfo file_0 67 17 67 18
  def loc_35 : location_info := LocationInfo file_0 67 17 67 18
  def loc_36 : location_info := LocationInfo file_0 64 4 66 5
  def loc_37 : location_info := LocationInfo file_0 65 8 65 12
  def loc_38 : location_info := LocationInfo file_0 65 10 65 11
  def loc_39 : location_info := LocationInfo file_0 65 8 65 12
  def loc_40 : location_info := LocationInfo file_0 65 8 65 12
  def loc_41 : location_info := LocationInfo file_0 65 10 65 11
  def loc_43 : location_info := LocationInfo file_0 63 11 63 33
  def loc_44 : location_info := LocationInfo file_0 63 11 63 16
  def loc_45 : location_info := LocationInfo file_0 63 11 63 12
  def loc_46 : location_info := LocationInfo file_0 63 11 63 12
  def loc_47 : location_info := LocationInfo file_0 63 15 63 16
  def loc_48 : location_info := LocationInfo file_0 63 15 63 16
  def loc_49 : location_info := LocationInfo file_0 63 20 63 33
  def loc_50 : location_info := LocationInfo file_0 63 20 63 26
  def loc_51 : location_info := LocationInfo file_0 63 20 63 26
  def loc_52 : location_info := LocationInfo file_0 63 20 63 26
  def loc_53 : location_info := LocationInfo file_0 63 20 63 23
  def loc_54 : location_info := LocationInfo file_0 63 20 63 23
  def loc_55 : location_info := LocationInfo file_0 63 24 63 25
  def loc_56 : location_info := LocationInfo file_0 63 24 63 25
  def loc_57 : location_info := LocationInfo file_0 63 30 63 33
  def loc_58 : location_info := LocationInfo file_0 63 30 63 33
  def loc_59 : location_info := LocationInfo file_0 59 4 59 10
  def loc_60 : location_info := LocationInfo file_0 59 4 59 10
  def loc_61 : location_info := LocationInfo file_0 59 4 59 7
  def loc_62 : location_info := LocationInfo file_0 59 4 59 7
  def loc_63 : location_info := LocationInfo file_0 59 8 59 9
  def loc_64 : location_info := LocationInfo file_0 59 8 59 9
  def loc_65 : location_info := LocationInfo file_0 59 13 59 19
  def loc_66 : location_info := LocationInfo file_0 59 13 59 19
  def loc_67 : location_info := LocationInfo file_0 59 13 59 19
  def loc_68 : location_info := LocationInfo file_0 59 13 59 16
  def loc_69 : location_info := LocationInfo file_0 59 13 59 16
  def loc_70 : location_info := LocationInfo file_0 59 17 59 18
  def loc_71 : location_info := LocationInfo file_0 59 17 59 18
  def loc_72 : location_info := LocationInfo file_0 56 4 58 5
  def loc_73 : location_info := LocationInfo file_0 57 8 57 12
  def loc_74 : location_info := LocationInfo file_0 57 10 57 11
  def loc_75 : location_info := LocationInfo file_0 57 8 57 12
  def loc_76 : location_info := LocationInfo file_0 57 8 57 12
  def loc_77 : location_info := LocationInfo file_0 57 10 57 11
  def loc_79 : location_info := LocationInfo file_0 55 11 55 33
  def loc_80 : location_info := LocationInfo file_0 55 11 55 16
  def loc_81 : location_info := LocationInfo file_0 55 11 55 12
  def loc_82 : location_info := LocationInfo file_0 55 11 55 12
  def loc_83 : location_info := LocationInfo file_0 55 15 55 16
  def loc_84 : location_info := LocationInfo file_0 55 15 55 16
  def loc_85 : location_info := LocationInfo file_0 55 20 55 33
  def loc_86 : location_info := LocationInfo file_0 55 20 55 26
  def loc_87 : location_info := LocationInfo file_0 55 20 55 26
  def loc_88 : location_info := LocationInfo file_0 55 20 55 26
  def loc_89 : location_info := LocationInfo file_0 55 20 55 23
  def loc_90 : location_info := LocationInfo file_0 55 20 55 23
  def loc_91 : location_info := LocationInfo file_0 55 24 55 25
  def loc_92 : location_info := LocationInfo file_0 55 24 55 25
  def loc_93 : location_info := LocationInfo file_0 55 30 55 33
  def loc_94 : location_info := LocationInfo file_0 55 30 55 33
  def loc_95 : location_info := LocationInfo file_0 51 9 51 14
  def loc_96 : location_info := LocationInfo file_0 51 9 51 10
  def loc_97 : location_info := LocationInfo file_0 51 9 51 10
  def loc_98 : location_info := LocationInfo file_0 51 13 51 14
  def loc_99 : location_info := LocationInfo file_0 51 13 51 14
  def loc_100 : location_info := LocationInfo file_0 47 12 47 18
  def loc_101 : location_info := LocationInfo file_0 47 12 47 18
  def loc_102 : location_info := LocationInfo file_0 47 12 47 18
  def loc_103 : location_info := LocationInfo file_0 47 12 47 15
  def loc_104 : location_info := LocationInfo file_0 47 12 47 15
  def loc_105 : location_info := LocationInfo file_0 47 16 47 17
  def loc_106 : location_info := LocationInfo file_0 47 16 47 17
  def loc_109 : location_info := LocationInfo file_0 46 10 46 12
  def loc_110 : location_info := LocationInfo file_0 46 10 46 12
  def loc_113 : location_info := LocationInfo file_0 45 10 45 12
  def loc_114 : location_info := LocationInfo file_0 45 10 45 12
  def loc_119 : location_info := LocationInfo file_0 89 2 94 3
  def loc_120 : location_info := LocationInfo file_0 90 2 94 3
  def loc_121 : location_info := LocationInfo file_0 91 6 91 37
  def loc_122 : location_info := LocationInfo file_0 92 6 92 28
  def loc_123 : location_info := LocationInfo file_0 93 6 93 28
  def loc_124 : location_info := LocationInfo file_0 93 6 93 11
  def loc_125 : location_info := LocationInfo file_0 93 6 93 11
  def loc_126 : location_info := LocationInfo file_0 93 12 93 15
  def loc_127 : location_info := LocationInfo file_0 93 12 93 15
  def loc_128 : location_info := LocationInfo file_0 93 17 93 22
  def loc_129 : location_info := LocationInfo file_0 93 17 93 18
  def loc_130 : location_info := LocationInfo file_0 93 17 93 18
  def loc_131 : location_info := LocationInfo file_0 93 21 93 22
  def loc_132 : location_info := LocationInfo file_0 93 24 93 26
  def loc_133 : location_info := LocationInfo file_0 93 24 93 26
  def loc_134 : location_info := LocationInfo file_0 92 6 92 11
  def loc_135 : location_info := LocationInfo file_0 92 6 92 11
  def loc_136 : location_info := LocationInfo file_0 92 12 92 15
  def loc_137 : location_info := LocationInfo file_0 92 12 92 15
  def loc_138 : location_info := LocationInfo file_0 92 17 92 19
  def loc_139 : location_info := LocationInfo file_0 92 17 92 19
  def loc_140 : location_info := LocationInfo file_0 92 21 92 26
  def loc_141 : location_info := LocationInfo file_0 92 21 92 22
  def loc_142 : location_info := LocationInfo file_0 92 21 92 22
  def loc_143 : location_info := LocationInfo file_0 92 25 92 26
  def loc_144 : location_info := LocationInfo file_0 91 14 91 36
  def loc_145 : location_info := LocationInfo file_0 91 14 91 23
  def loc_146 : location_info := LocationInfo file_0 91 14 91 23
  def loc_147 : location_info := LocationInfo file_0 91 24 91 27
  def loc_148 : location_info := LocationInfo file_0 91 24 91 27
  def loc_149 : location_info := LocationInfo file_0 91 29 91 31
  def loc_150 : location_info := LocationInfo file_0 91 29 91 31
  def loc_151 : location_info := LocationInfo file_0 91 33 91 35
  def loc_152 : location_info := LocationInfo file_0 91 33 91 35
  def loc_155 : location_info := LocationInfo file_0 89 2 94 3
  def loc_156 : location_info := LocationInfo file_0 89 6 89 13
  def loc_157 : location_info := LocationInfo file_0 89 6 89 8
  def loc_158 : location_info := LocationInfo file_0 89 6 89 8
  def loc_159 : location_info := LocationInfo file_0 89 11 89 13
  def loc_160 : location_info := LocationInfo file_0 89 11 89 13

  /- Definition of function [partition]. -/
  def impl_partition : function := {
    f_args := [
      ("arr", void*),
      ("lo", it_layout i32),
      ("hi", it_layout i32)
    ],
    f_local_vars := [
      ("i", it_layout i32),
      ("key", it_layout i32),
      ("j", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp i32 }
          LocInfoE loc_113 (use{IntOp i32} (LocInfoE loc_114 ("lo"))) ;
        "j" <-{ IntOp i32 }
          LocInfoE loc_109 (use{IntOp i32} (LocInfoE loc_110 ("hi"))) ;
        "key" <-{ IntOp i32 }
          LocInfoE loc_100 (use{IntOp i32} (LocInfoE loc_102 ((LocInfoE loc_103 (!{PtrOp} (LocInfoE loc_104 ("arr")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_105 (use{IntOp i32} (LocInfoE loc_106 ("i"))))))) ;
        locinfo: loc_5 ;
        Goto "#1"
      ]> (
      <[ "#1" :=
        locinfo: loc_95 ;
        if{IntOp i32, none}: LocInfoE loc_95 ((LocInfoE loc_96 (use{IntOp i32} (LocInfoE loc_97 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_98 (use{IntOp i32} (LocInfoE loc_99 ("j")))))
        then
        locinfo: loc_19 ;
          Goto "#2"
        else
        locinfo: loc_6 ;
          Goto "#3"
      ]> (
      <[ "#2" :=
        locinfo: loc_19 ;
        Goto "#4"
      ]> (
      <[ "#3" :=
        locinfo: loc_6 ;
        LocInfoE loc_11 ((LocInfoE loc_12 (!{PtrOp} (LocInfoE loc_13 ("arr")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_14 (use{IntOp i32} (LocInfoE loc_15 ("i"))))) <-{ IntOp i32 }
          LocInfoE loc_16 (use{IntOp i32} (LocInfoE loc_17 ("key"))) ;
        locinfo: loc_7 ;
        Return (LocInfoE loc_8 (use{IntOp i32} (LocInfoE loc_9 ("i"))))
      ]> (
      <[ "#4" :=
        locinfo: loc_79 ;
        if{IntOp i32, none}: LocInfoE loc_79 ((LocInfoE loc_80 ((LocInfoE loc_81 (use{IntOp i32} (LocInfoE loc_82 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_83 (use{IntOp i32} (LocInfoE loc_84 ("j")))))) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_85 ((LocInfoE loc_86 (use{IntOp i32} (LocInfoE loc_88 ((LocInfoE loc_89 (!{PtrOp} (LocInfoE loc_90 ("arr")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_91 (use{IntOp i32} (LocInfoE loc_92 ("j")))))))) ≥{IntOp i32, IntOp i32, i32} (LocInfoE loc_93 (use{IntOp i32} (LocInfoE loc_94 ("key")))))))
        then
        locinfo: loc_73 ;
          Goto "#5"
        else
        locinfo: loc_20 ;
          Goto "#6"
      ]> (
      <[ "#5" :=
        locinfo: loc_73 ;
        LocInfoE loc_74 ("j") <-{ IntOp i32 }
          LocInfoE loc_75 ((LocInfoE loc_76 (use{IntOp i32} (LocInfoE loc_77 ("j")))) -{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_19 ;
        Goto "#4"
      ]> (
      <[ "#6" :=
        locinfo: loc_20 ;
        LocInfoE loc_60 ((LocInfoE loc_61 (!{PtrOp} (LocInfoE loc_62 ("arr")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_63 (use{IntOp i32} (LocInfoE loc_64 ("i"))))) <-{ IntOp i32 }
          LocInfoE loc_65 (use{IntOp i32} (LocInfoE loc_67 ((LocInfoE loc_68 (!{PtrOp} (LocInfoE loc_69 ("arr")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_70 (use{IntOp i32} (LocInfoE loc_71 ("j"))))))) ;
        locinfo: loc_21 ;
        Goto "#7"
      ]> (
      <[ "#7" :=
        locinfo: loc_43 ;
        if{IntOp i32, none}: LocInfoE loc_43 ((LocInfoE loc_44 ((LocInfoE loc_45 (use{IntOp i32} (LocInfoE loc_46 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_47 (use{IntOp i32} (LocInfoE loc_48 ("j")))))) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_49 ((LocInfoE loc_50 (use{IntOp i32} (LocInfoE loc_52 ((LocInfoE loc_53 (!{PtrOp} (LocInfoE loc_54 ("arr")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_55 (use{IntOp i32} (LocInfoE loc_56 ("i")))))))) ≤{IntOp i32, IntOp i32, i32} (LocInfoE loc_57 (use{IntOp i32} (LocInfoE loc_58 ("key")))))))
        then
        locinfo: loc_37 ;
          Goto "#8"
        else
        locinfo: loc_22 ;
          Goto "#9"
      ]> (
      <[ "#8" :=
        locinfo: loc_37 ;
        LocInfoE loc_38 ("i") <-{ IntOp i32 }
          LocInfoE loc_39 ((LocInfoE loc_40 (use{IntOp i32} (LocInfoE loc_41 ("i")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_21 ;
        Goto "#7"
      ]> (
      <[ "#9" :=
        locinfo: loc_22 ;
        LocInfoE loc_24 ((LocInfoE loc_25 (!{PtrOp} (LocInfoE loc_26 ("arr")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_27 (use{IntOp i32} (LocInfoE loc_28 ("j"))))) <-{ IntOp i32 }
          LocInfoE loc_29 (use{IntOp i32} (LocInfoE loc_31 ((LocInfoE loc_32 (!{PtrOp} (LocInfoE loc_33 ("arr")))) at_offset{it_layout i32, PtrOp, IntOp i32} (LocInfoE loc_34 (use{IntOp i32} (LocInfoE loc_35 ("i"))))))) ;
        locinfo: loc_5 ;
        Goto "#1"
      ]> ∅)))))))))
    )
  }

  /- Definition of function [qsort]. -/
  def impl_qsort (global_partition global_qsort : loc): function := {
    f_args := [
      ("arr", void*),
      ("lo", it_layout i32),
      ("hi", it_layout i32)
    ],
    f_local_vars := [
      ("k", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_156 ;
        if{IntOp i32, none}: LocInfoE loc_156 ((LocInfoE loc_157 (use{IntOp i32} (LocInfoE loc_158 ("lo")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_159 (use{IntOp i32} (LocInfoE loc_160 ("hi")))))
        then
        Goto "#1"
        else
        Goto "#2"
      ]> (
      <[ "#1" :=
        "k" <-{ IntOp i32 }
          LocInfoE loc_144 (Call (LocInfoE loc_146 (global_partition)) [ LocInfoE loc_147 (use{PtrOp} (LocInfoE loc_148 ("arr"))) ,
          LocInfoE loc_149 (use{IntOp i32} (LocInfoE loc_150 ("lo"))) ,
          LocInfoE loc_151 (use{IntOp i32} (LocInfoE loc_152 ("hi"))) ]) ;
        locinfo: loc_122 ;
        expr: (LocInfoE loc_122 (Call (LocInfoE loc_135 (global_qsort)) [ LocInfoE loc_136 (use{PtrOp} (LocInfoE loc_137 ("arr"))) ,
        LocInfoE loc_138 (use{IntOp i32} (LocInfoE loc_139 ("lo"))) ,
        LocInfoE loc_140 ((LocInfoE loc_141 (use{IntOp i32} (LocInfoE loc_142 ("k")))) -{IntOp i32, IntOp i32} (LocInfoE loc_143 (i2v 1 i32))) ])) ;
        locinfo: loc_123 ;
        expr: (LocInfoE loc_123 (Call (LocInfoE loc_125 (global_qsort)) [ LocInfoE loc_126 (use{PtrOp} (LocInfoE loc_127 ("arr"))) ,
        LocInfoE loc_128 ((LocInfoE loc_129 (use{IntOp i32} (LocInfoE loc_130 ("k")))) +{IntOp i32, IntOp i32} (LocInfoE loc_131 (i2v 1 i32))) ,
        LocInfoE loc_132 (use{IntOp i32} (LocInfoE loc_133 ("hi"))) ])) ;
        Return (VOID)
      ]> (
      <[ "#2" :=
        Return (VOID)
      ]> ∅))
    )
  }
end code
end RefinedCExamples.examples.quick_sort.generated_code
