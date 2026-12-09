import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t09_switch.generated_code
/- Generated from [tutorial/t09_switch.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "tutorial/t09_switch.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 14 2 14 12
  def loc_12 : location_info := LocationInfo file_1 16 2 21 3
  def loc_13 : location_info := LocationInfo file_1 23 2 23 11
  def loc_14 : location_info := LocationInfo file_1 23 9 23 10
  def loc_15 : location_info := LocationInfo file_1 23 9 23 10
  def loc_16 : location_info := LocationInfo file_1 16 13 21 3
  def loc_17 : location_info := LocationInfo file_1 17 2 17 14
  def loc_19 : location_info := LocationInfo file_1 17 10 17 14
  def loc_20 : location_info := LocationInfo file_1 18 2 18 14
  def loc_22 : location_info := LocationInfo file_1 18 10 18 14
  def loc_23 : location_info := LocationInfo file_1 19 2 19 14
  def loc_25 : location_info := LocationInfo file_1 19 10 19 14
  def loc_26 : location_info := LocationInfo file_1 20 2 20 14
  def loc_28 : location_info := LocationInfo file_1 20 10 20 14
  def loc_29 : location_info := LocationInfo file_1 20 10 20 11
  def loc_30 : location_info := LocationInfo file_1 19 10 19 11
  def loc_31 : location_info := LocationInfo file_1 18 10 18 11
  def loc_32 : location_info := LocationInfo file_1 17 10 17 11
  def loc_33 : location_info := LocationInfo file_1 16 10 16 11
  def loc_34 : location_info := LocationInfo file_1 16 10 16 11
  def loc_35 : location_info := LocationInfo file_1 14 10 14 11
  def loc_36 : location_info := LocationInfo file_1 14 10 14 11
  def loc_41 : location_info := LocationInfo file_1 31 2 31 12
  def loc_42 : location_info := LocationInfo file_1 33 2 39 3
  def loc_43 : location_info := LocationInfo file_1 41 2 41 11
  def loc_44 : location_info := LocationInfo file_1 41 9 41 10
  def loc_45 : location_info := LocationInfo file_1 41 9 41 10
  def loc_46 : location_info := LocationInfo file_1 33 13 39 3
  def loc_47 : location_info := LocationInfo file_1 34 2 34 14
  def loc_49 : location_info := LocationInfo file_1 34 10 34 14
  def loc_50 : location_info := LocationInfo file_1 35 2 35 14
  def loc_52 : location_info := LocationInfo file_1 35 10 35 14
  def loc_53 : location_info := LocationInfo file_1 36 2 36 14
  def loc_55 : location_info := LocationInfo file_1 36 10 36 14
  def loc_56 : location_info := LocationInfo file_1 37 2 37 14
  def loc_58 : location_info := LocationInfo file_1 37 10 37 14
  def loc_59 : location_info := LocationInfo file_1 38 2 38 15
  def loc_61 : location_info := LocationInfo file_1 38 11 38 15
  def loc_62 : location_info := LocationInfo file_1 38 11 38 12
  def loc_63 : location_info := LocationInfo file_1 37 10 37 11
  def loc_64 : location_info := LocationInfo file_1 36 10 36 11
  def loc_65 : location_info := LocationInfo file_1 35 10 35 11
  def loc_66 : location_info := LocationInfo file_1 34 10 34 11
  def loc_67 : location_info := LocationInfo file_1 33 10 33 11
  def loc_68 : location_info := LocationInfo file_1 33 10 33 11
  def loc_69 : location_info := LocationInfo file_1 31 10 31 11
  def loc_70 : location_info := LocationInfo file_1 31 10 31 11
  def loc_75 : location_info := LocationInfo file_1 48 2 48 12
  def loc_76 : location_info := LocationInfo file_1 50 2 56 3
  def loc_77 : location_info := LocationInfo file_1 58 2 58 11
  def loc_78 : location_info := LocationInfo file_1 58 9 58 10
  def loc_79 : location_info := LocationInfo file_1 58 9 58 10
  def loc_80 : location_info := LocationInfo file_1 50 13 56 3
  def loc_81 : location_info := LocationInfo file_1 51 2 51 14
  def loc_83 : location_info := LocationInfo file_1 51 10 51 14
  def loc_84 : location_info := LocationInfo file_1 51 15 51 21
  def loc_85 : location_info := LocationInfo file_1 52 2 52 14
  def loc_87 : location_info := LocationInfo file_1 52 10 52 14
  def loc_88 : location_info := LocationInfo file_1 52 15 52 21
  def loc_89 : location_info := LocationInfo file_1 53 2 53 14
  def loc_91 : location_info := LocationInfo file_1 53 10 53 14
  def loc_92 : location_info := LocationInfo file_1 53 15 53 21
  def loc_93 : location_info := LocationInfo file_1 54 2 54 14
  def loc_95 : location_info := LocationInfo file_1 54 10 54 14
  def loc_96 : location_info := LocationInfo file_1 54 15 54 21
  def loc_97 : location_info := LocationInfo file_1 55 2 55 14
  def loc_99 : location_info := LocationInfo file_1 55 10 55 14
  def loc_100 : location_info := LocationInfo file_1 55 15 55 21
  def loc_101 : location_info := LocationInfo file_1 55 10 55 11
  def loc_102 : location_info := LocationInfo file_1 54 10 54 11
  def loc_103 : location_info := LocationInfo file_1 53 10 53 11
  def loc_104 : location_info := LocationInfo file_1 52 10 52 11
  def loc_105 : location_info := LocationInfo file_1 51 10 51 11
  def loc_106 : location_info := LocationInfo file_1 50 10 50 11
  def loc_107 : location_info := LocationInfo file_1 50 10 50 11
  def loc_108 : location_info := LocationInfo file_1 48 10 48 11
  def loc_109 : location_info := LocationInfo file_1 48 10 48 11
  def loc_114 : location_info := LocationInfo file_1 66 2 66 12
  def loc_115 : location_info := LocationInfo file_1 68 2 68 22
  def loc_116 : location_info := LocationInfo file_1 69 2 80 3
  def loc_117 : location_info := LocationInfo file_1 82 2 82 11
  def loc_118 : location_info := LocationInfo file_1 82 9 82 10
  def loc_119 : location_info := LocationInfo file_1 82 9 82 10
  def loc_120 : location_info := LocationInfo file_1 69 17 80 3
  def loc_121 : location_info := LocationInfo file_1 70 2 79 26
  def loc_123 : location_info := LocationInfo file_1 74 10 79 26
  def loc_125 : location_info := LocationInfo file_1 74 13 79 11
  def loc_126 : location_info := LocationInfo file_1 74 15 74 19
  def loc_127 : location_info := LocationInfo file_1 75 2 75 14
  def loc_129 : location_info := LocationInfo file_1 75 10 75 14
  def loc_130 : location_info := LocationInfo file_1 76 2 76 14
  def loc_132 : location_info := LocationInfo file_1 76 10 76 14
  def loc_133 : location_info := LocationInfo file_1 77 2 77 14
  def loc_135 : location_info := LocationInfo file_1 77 10 77 14
  def loc_136 : location_info := LocationInfo file_1 78 12 78 16
  def loc_137 : location_info := LocationInfo file_1 78 14 78 15
  def loc_138 : location_info := LocationInfo file_1 78 12 78 16
  def loc_139 : location_info := LocationInfo file_1 78 12 78 16
  def loc_140 : location_info := LocationInfo file_1 78 14 78 15
  def loc_142 : location_info := LocationInfo file_1 77 10 77 11
  def loc_143 : location_info := LocationInfo file_1 76 10 76 11
  def loc_144 : location_info := LocationInfo file_1 75 10 75 11
  def loc_145 : location_info := LocationInfo file_1 74 15 74 16
  def loc_146 : location_info := LocationInfo file_1 79 19 79 24
  def loc_147 : location_info := LocationInfo file_1 79 19 79 20
  def loc_148 : location_info := LocationInfo file_1 79 19 79 20
  def loc_149 : location_info := LocationInfo file_1 79 23 79 24
  def loc_150 : location_info := LocationInfo file_1 69 10 69 15
  def loc_151 : location_info := LocationInfo file_1 69 10 69 11
  def loc_152 : location_info := LocationInfo file_1 69 10 69 11
  def loc_153 : location_info := LocationInfo file_1 69 14 69 15
  def loc_154 : location_info := LocationInfo file_1 68 10 68 21
  def loc_155 : location_info := LocationInfo file_1 68 10 68 17
  def loc_156 : location_info := LocationInfo file_1 68 11 68 12
  def loc_157 : location_info := LocationInfo file_1 68 11 68 12
  def loc_158 : location_info := LocationInfo file_1 68 15 68 16
  def loc_159 : location_info := LocationInfo file_1 68 20 68 21
  def loc_162 : location_info := LocationInfo file_1 66 10 66 11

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

  /- Definition of function [test_switch]. -/
  def impl_test_switch : function := {
    f_args := [
      ("i", it_layout i32)
    ],
    f_local_vars := [
      ("o", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "o" <-{ IntOp i32 }
          LocInfoE loc_35 (use{IntOp i32} (LocInfoE loc_36 ("i"))) ;
        locinfo: loc_12 ;
        Switch i32
          (LocInfoE loc_33 (use{IntOp i32} (LocInfoE loc_34 ("i"))))
          (
            <[ 0 := 0 ]> (
            <[ 1 := 1 ]> (
            <[ 2 := 2 ]> (
            <[ 3 := 3 ]> ∅)))
          )
          (
            (locinfo: loc_17 ;
            Goto "#2") ::
            (locinfo: loc_20 ;
            Goto "#3") ::
            (locinfo: loc_23 ;
            Goto "#4") ::
            (locinfo: loc_26 ;
            Goto "#5") :: []
          )
          (locinfo: loc_13 ;
          Goto "#1")
      ]> (
      <[ "#1" :=
        locinfo: loc_13 ;
        Return (LocInfoE loc_14 (use{IntOp i32} (LocInfoE loc_15 ("o"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_19 ;
        LocInfoE loc_32 ("o") <-{ IntOp i32 }
          LocInfoE loc_19 ((LocInfoE loc_19 (use{IntOp i32} (LocInfoE loc_32 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_19 (i2v 1 i32))) ;
        locinfo: loc_20 ;
        Goto "#3"
      ]> (
      <[ "#3" :=
        locinfo: loc_22 ;
        LocInfoE loc_31 ("o") <-{ IntOp i32 }
          LocInfoE loc_22 ((LocInfoE loc_22 (use{IntOp i32} (LocInfoE loc_31 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_22 (i2v 1 i32))) ;
        locinfo: loc_23 ;
        Goto "#4"
      ]> (
      <[ "#4" :=
        locinfo: loc_25 ;
        LocInfoE loc_30 ("o") <-{ IntOp i32 }
          LocInfoE loc_25 ((LocInfoE loc_25 (use{IntOp i32} (LocInfoE loc_30 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_25 (i2v 1 i32))) ;
        locinfo: loc_26 ;
        Goto "#5"
      ]> (
      <[ "#5" :=
        locinfo: loc_28 ;
        LocInfoE loc_29 ("o") <-{ IntOp i32 }
          LocInfoE loc_28 ((LocInfoE loc_28 (use{IntOp i32} (LocInfoE loc_29 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_28 (i2v 1 i32))) ;
        locinfo: loc_13 ;
        Goto "#1"
      ]> (
      <[ "#6" :=
        locinfo: loc_13 ;
        Goto "#1"
      ]> ∅))))))
    )
  }

  /- Definition of function [test_switch_default]. -/
  def impl_test_switch_default : function := {
    f_args := [
      ("i", it_layout i32)
    ],
    f_local_vars := [
      ("o", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "o" <-{ IntOp i32 }
          LocInfoE loc_69 (use{IntOp i32} (LocInfoE loc_70 ("i"))) ;
        locinfo: loc_42 ;
        Switch i32
          (LocInfoE loc_67 (use{IntOp i32} (LocInfoE loc_68 ("i"))))
          (
            <[ 0 := 0 ]> (
            <[ 1 := 1 ]> (
            <[ 2 := 2 ]> (
            <[ 3 := 3 ]> ∅)))
          )
          (
            (locinfo: loc_47 ;
            Goto "#2") ::
            (locinfo: loc_50 ;
            Goto "#3") ::
            (locinfo: loc_53 ;
            Goto "#4") ::
            (locinfo: loc_56 ;
            Goto "#5") :: []
          )
          (locinfo: loc_59 ;
          Goto "#6")
      ]> (
      <[ "#1" :=
        locinfo: loc_43 ;
        Return (LocInfoE loc_44 (use{IntOp i32} (LocInfoE loc_45 ("o"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_49 ;
        LocInfoE loc_66 ("o") <-{ IntOp i32 }
          LocInfoE loc_49 ((LocInfoE loc_49 (use{IntOp i32} (LocInfoE loc_66 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_49 (i2v 1 i32))) ;
        locinfo: loc_50 ;
        Goto "#3"
      ]> (
      <[ "#3" :=
        locinfo: loc_52 ;
        LocInfoE loc_65 ("o") <-{ IntOp i32 }
          LocInfoE loc_52 ((LocInfoE loc_52 (use{IntOp i32} (LocInfoE loc_65 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_52 (i2v 1 i32))) ;
        locinfo: loc_53 ;
        Goto "#4"
      ]> (
      <[ "#4" :=
        locinfo: loc_55 ;
        LocInfoE loc_64 ("o") <-{ IntOp i32 }
          LocInfoE loc_55 ((LocInfoE loc_55 (use{IntOp i32} (LocInfoE loc_64 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_55 (i2v 1 i32))) ;
        locinfo: loc_56 ;
        Goto "#5"
      ]> (
      <[ "#5" :=
        locinfo: loc_58 ;
        LocInfoE loc_63 ("o") <-{ IntOp i32 }
          LocInfoE loc_58 ((LocInfoE loc_58 (use{IntOp i32} (LocInfoE loc_63 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_58 (i2v 1 i32))) ;
        locinfo: loc_59 ;
        Goto "#6"
      ]> (
      <[ "#6" :=
        locinfo: loc_61 ;
        LocInfoE loc_62 ("o") <-{ IntOp i32 }
          LocInfoE loc_61 ((LocInfoE loc_61 (use{IntOp i32} (LocInfoE loc_62 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_61 (i2v 1 i32))) ;
        locinfo: loc_43 ;
        Goto "#1"
      ]> (
      <[ "#7" :=
        locinfo: loc_43 ;
        Goto "#1"
      ]> ∅)))))))
    )
  }

  /- Definition of function [incr_less_than_5]. -/
  def impl_incr_less_than_5 : function := {
    f_args := [
      ("i", it_layout i32)
    ],
    f_local_vars := [
      ("o", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "o" <-{ IntOp i32 }
          LocInfoE loc_108 (use{IntOp i32} (LocInfoE loc_109 ("i"))) ;
        locinfo: loc_76 ;
        Switch i32
          (LocInfoE loc_106 (use{IntOp i32} (LocInfoE loc_107 ("i"))))
          (
            <[ 0 := 0 ]> (
            <[ 1 := 1 ]> (
            <[ 2 := 2 ]> (
            <[ 3 := 3 ]> (
            <[ 4 := 4 ]> ∅))))
          )
          (
            (locinfo: loc_81 ;
            Goto "#2") ::
            (locinfo: loc_85 ;
            Goto "#3") ::
            (locinfo: loc_89 ;
            Goto "#4") ::
            (locinfo: loc_93 ;
            Goto "#5") ::
            (locinfo: loc_97 ;
            Goto "#6") :: []
          )
          (locinfo: loc_77 ;
          Goto "#1")
      ]> (
      <[ "#1" :=
        locinfo: loc_77 ;
        Return (LocInfoE loc_78 (use{IntOp i32} (LocInfoE loc_79 ("o"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_83 ;
        LocInfoE loc_105 ("o") <-{ IntOp i32 }
          LocInfoE loc_83 ((LocInfoE loc_83 (use{IntOp i32} (LocInfoE loc_105 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_83 (i2v 1 i32))) ;
        locinfo: loc_77 ;
        Goto "#1"
      ]> (
      <[ "#3" :=
        locinfo: loc_87 ;
        LocInfoE loc_104 ("o") <-{ IntOp i32 }
          LocInfoE loc_87 ((LocInfoE loc_87 (use{IntOp i32} (LocInfoE loc_104 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_87 (i2v 1 i32))) ;
        locinfo: loc_77 ;
        Goto "#1"
      ]> (
      <[ "#4" :=
        locinfo: loc_91 ;
        LocInfoE loc_103 ("o") <-{ IntOp i32 }
          LocInfoE loc_91 ((LocInfoE loc_91 (use{IntOp i32} (LocInfoE loc_103 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_91 (i2v 1 i32))) ;
        locinfo: loc_77 ;
        Goto "#1"
      ]> (
      <[ "#5" :=
        locinfo: loc_95 ;
        LocInfoE loc_102 ("o") <-{ IntOp i32 }
          LocInfoE loc_95 ((LocInfoE loc_95 (use{IntOp i32} (LocInfoE loc_102 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_95 (i2v 1 i32))) ;
        locinfo: loc_77 ;
        Goto "#1"
      ]> (
      <[ "#6" :=
        locinfo: loc_99 ;
        LocInfoE loc_101 ("o") <-{ IntOp i32 }
          LocInfoE loc_99 ((LocInfoE loc_99 (use{IntOp i32} (LocInfoE loc_101 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_99 (i2v 1 i32))) ;
        locinfo: loc_77 ;
        Goto "#1"
      ]> (
      <[ "#7" :=
        locinfo: loc_77 ;
        Goto "#1"
      ]> ∅)))))))
    )
  }

  /- Definition of function [duffs_identity]. -/
  def impl_duffs_identity : function := {
    f_args := [
      ("i", it_layout i32)
    ],
    f_local_vars := [
      ("o", it_layout i32),
      ("n", it_layout i32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "o" <-{ IntOp i32 } LocInfoE loc_162 (i2v 0 i32) ;
        "n" <-{ IntOp i32 }
          LocInfoE loc_154 ((LocInfoE loc_155 ((LocInfoE loc_156 (use{IntOp i32} (LocInfoE loc_157 ("i")))) +{IntOp i32, IntOp i32} (LocInfoE loc_158 (i2v 3 i32)))) /{IntOp i32, IntOp i32} (LocInfoE loc_159 (i2v 4 i32))) ;
        locinfo: loc_116 ;
        Switch i32
          (LocInfoE loc_150 ((LocInfoE loc_151 (use{IntOp i32} (LocInfoE loc_152 ("i")))) %{IntOp i32, IntOp i32} (LocInfoE loc_153 (i2v 4 i32))))
          (
            <[ 0 := 0 ]> (
            <[ 3 := 1 ]> (
            <[ 2 := 2 ]> (
            <[ 1 := 3 ]> ∅)))
          )
          (
            (locinfo: loc_121 ;
            Goto "#2") ::
            (locinfo: loc_127 ;
            Goto "#3") ::
            (locinfo: loc_130 ;
            Goto "#4") ::
            (locinfo: loc_133 ;
            Goto "#8") :: []
          )
          (locinfo: loc_117 ;
          Goto "#1")
      ]> (
      <[ "#1" :=
        locinfo: loc_117 ;
        Return (LocInfoE loc_118 (use{IntOp i32} (LocInfoE loc_119 ("o"))))
      ]> (
      <[ "#2" :=
        locinfo: loc_123 ;
        Goto "#6"
      ]> (
      <[ "#3" :=
        locinfo: loc_129 ;
        LocInfoE loc_144 ("o") <-{ IntOp i32 }
          LocInfoE loc_129 ((LocInfoE loc_129 (use{IntOp i32} (LocInfoE loc_144 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_129 (i2v 1 i32))) ;
        locinfo: loc_130 ;
        Goto "#4"
      ]> (
      <[ "#4" :=
        locinfo: loc_132 ;
        LocInfoE loc_143 ("o") <-{ IntOp i32 }
          LocInfoE loc_132 ((LocInfoE loc_132 (use{IntOp i32} (LocInfoE loc_143 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_132 (i2v 1 i32))) ;
        locinfo: loc_133 ;
        Goto "#8"
      ]> (
      <[ "#5" :=
        locinfo: loc_146 ;
        if{IntOp i32, none}: LocInfoE loc_146 ((LocInfoE loc_147 (use{IntOp i32} (LocInfoE loc_148 ("n")))) >{IntOp i32, IntOp i32, i32} (LocInfoE loc_149 (i2v 0 i32)))
        then
        locinfo: loc_123 ;
          Goto "#6"
        else
        locinfo: loc_117 ;
          Goto "#7"
      ]> (
      <[ "#6" :=
        locinfo: loc_126 ;
        LocInfoE loc_145 ("o") <-{ IntOp i32 }
          LocInfoE loc_126 ((LocInfoE loc_126 (use{IntOp i32} (LocInfoE loc_145 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_126 (i2v 1 i32))) ;
        locinfo: loc_127 ;
        Goto "#3"
      ]> (
      <[ "#7" :=
        locinfo: loc_117 ;
        Goto "#1"
      ]> (
      <[ "#8" :=
        locinfo: loc_135 ;
        LocInfoE loc_142 ("o") <-{ IntOp i32 }
          LocInfoE loc_135 ((LocInfoE loc_135 (use{IntOp i32} (LocInfoE loc_142 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_135 (i2v 1 i32))) ;
        locinfo: loc_136 ;
        LocInfoE loc_137 ("n") <-{ IntOp i32 }
          LocInfoE loc_138 ((LocInfoE loc_139 (use{IntOp i32} (LocInfoE loc_140 ("n")))) -{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        Goto "#5"
      ]> (
      <[ "#9" :=
        locinfo: loc_117 ;
        Goto "#1"
      ]> ∅)))))))))
    )
  }
end code
end RefinedCExamples.tutorial.t09_switch.generated_code
