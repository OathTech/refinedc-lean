From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [tutorial/t09_switch.c]. *)
Section code.
  Definition file_0 : string := "include/refinedc.h".
  Definition file_1 : string := "tutorial/t09_switch.c".
  Definition loc_2 : location_info := LocationInfo file_0 89 2 89 47.
  Definition loc_3 : location_info := LocationInfo file_0 89 9 89 46.
  Definition loc_4 : location_info := LocationInfo file_0 89 9 89 32.
  Definition loc_5 : location_info := LocationInfo file_0 89 33 89 37.
  Definition loc_6 : location_info := LocationInfo file_0 89 33 89 37.
  Definition loc_7 : location_info := LocationInfo file_0 89 39 89 45.
  Definition loc_8 : location_info := LocationInfo file_0 89 39 89 45.
  Definition loc_11 : location_info := LocationInfo file_1 101 2 101 12.
  Definition loc_12 : location_info := LocationInfo file_1 103 2 108 3.
  Definition loc_13 : location_info := LocationInfo file_1 110 2 110 11.
  Definition loc_14 : location_info := LocationInfo file_1 110 9 110 10.
  Definition loc_15 : location_info := LocationInfo file_1 110 9 110 10.
  Definition loc_16 : location_info := LocationInfo file_1 103 13 108 3.
  Definition loc_17 : location_info := LocationInfo file_1 103 14 104 14.
  Definition loc_19 : location_info := LocationInfo file_1 104 10 104 14.
  Definition loc_20 : location_info := LocationInfo file_1 104 14 105 14.
  Definition loc_22 : location_info := LocationInfo file_1 105 10 105 14.
  Definition loc_23 : location_info := LocationInfo file_1 105 14 106 14.
  Definition loc_25 : location_info := LocationInfo file_1 106 10 106 14.
  Definition loc_26 : location_info := LocationInfo file_1 106 14 107 14.
  Definition loc_28 : location_info := LocationInfo file_1 107 10 107 14.
  Definition loc_29 : location_info := LocationInfo file_1 107 10 107 11.
  Definition loc_30 : location_info := LocationInfo file_1 106 10 106 11.
  Definition loc_31 : location_info := LocationInfo file_1 105 10 105 11.
  Definition loc_32 : location_info := LocationInfo file_1 104 10 104 11.
  Definition loc_33 : location_info := LocationInfo file_1 103 10 103 11.
  Definition loc_34 : location_info := LocationInfo file_1 103 10 103 11.
  Definition loc_35 : location_info := LocationInfo file_1 101 10 101 11.
  Definition loc_36 : location_info := LocationInfo file_1 101 10 101 11.
  Definition loc_41 : location_info := LocationInfo file_1 118 2 118 12.
  Definition loc_42 : location_info := LocationInfo file_1 120 2 126 3.
  Definition loc_43 : location_info := LocationInfo file_1 128 2 128 11.
  Definition loc_44 : location_info := LocationInfo file_1 128 9 128 10.
  Definition loc_45 : location_info := LocationInfo file_1 128 9 128 10.
  Definition loc_46 : location_info := LocationInfo file_1 120 13 126 3.
  Definition loc_47 : location_info := LocationInfo file_1 120 14 121 14.
  Definition loc_49 : location_info := LocationInfo file_1 121 10 121 14.
  Definition loc_50 : location_info := LocationInfo file_1 121 14 122 14.
  Definition loc_52 : location_info := LocationInfo file_1 122 10 122 14.
  Definition loc_53 : location_info := LocationInfo file_1 122 14 123 14.
  Definition loc_55 : location_info := LocationInfo file_1 123 10 123 14.
  Definition loc_56 : location_info := LocationInfo file_1 123 14 124 14.
  Definition loc_58 : location_info := LocationInfo file_1 124 10 124 14.
  Definition loc_59 : location_info := LocationInfo file_1 124 14 125 15.
  Definition loc_61 : location_info := LocationInfo file_1 125 11 125 15.
  Definition loc_62 : location_info := LocationInfo file_1 125 11 125 12.
  Definition loc_63 : location_info := LocationInfo file_1 124 10 124 11.
  Definition loc_64 : location_info := LocationInfo file_1 123 10 123 11.
  Definition loc_65 : location_info := LocationInfo file_1 122 10 122 11.
  Definition loc_66 : location_info := LocationInfo file_1 121 10 121 11.
  Definition loc_67 : location_info := LocationInfo file_1 120 10 120 11.
  Definition loc_68 : location_info := LocationInfo file_1 120 10 120 11.
  Definition loc_69 : location_info := LocationInfo file_1 118 10 118 11.
  Definition loc_70 : location_info := LocationInfo file_1 118 10 118 11.
  Definition loc_75 : location_info := LocationInfo file_1 135 2 135 12.
  Definition loc_76 : location_info := LocationInfo file_1 137 2 143 3.
  Definition loc_77 : location_info := LocationInfo file_1 145 2 145 11.
  Definition loc_78 : location_info := LocationInfo file_1 145 9 145 10.
  Definition loc_79 : location_info := LocationInfo file_1 145 9 145 10.
  Definition loc_80 : location_info := LocationInfo file_1 137 13 143 3.
  Definition loc_81 : location_info := LocationInfo file_1 137 14 138 14.
  Definition loc_83 : location_info := LocationInfo file_1 138 10 138 14.
  Definition loc_84 : location_info := LocationInfo file_1 138 15 138 21.
  Definition loc_85 : location_info := LocationInfo file_1 138 21 139 14.
  Definition loc_87 : location_info := LocationInfo file_1 139 10 139 14.
  Definition loc_88 : location_info := LocationInfo file_1 139 15 139 21.
  Definition loc_89 : location_info := LocationInfo file_1 139 21 140 14.
  Definition loc_91 : location_info := LocationInfo file_1 140 10 140 14.
  Definition loc_92 : location_info := LocationInfo file_1 140 15 140 21.
  Definition loc_93 : location_info := LocationInfo file_1 140 21 141 14.
  Definition loc_95 : location_info := LocationInfo file_1 141 10 141 14.
  Definition loc_96 : location_info := LocationInfo file_1 141 15 141 21.
  Definition loc_97 : location_info := LocationInfo file_1 141 21 142 14.
  Definition loc_99 : location_info := LocationInfo file_1 142 10 142 14.
  Definition loc_100 : location_info := LocationInfo file_1 142 15 142 21.
  Definition loc_101 : location_info := LocationInfo file_1 142 10 142 11.
  Definition loc_102 : location_info := LocationInfo file_1 141 10 141 11.
  Definition loc_103 : location_info := LocationInfo file_1 140 10 140 11.
  Definition loc_104 : location_info := LocationInfo file_1 139 10 139 11.
  Definition loc_105 : location_info := LocationInfo file_1 138 10 138 11.
  Definition loc_106 : location_info := LocationInfo file_1 137 10 137 11.
  Definition loc_107 : location_info := LocationInfo file_1 137 10 137 11.
  Definition loc_108 : location_info := LocationInfo file_1 135 10 135 11.
  Definition loc_109 : location_info := LocationInfo file_1 135 10 135 11.
  Definition loc_114 : location_info := LocationInfo file_1 153 2 153 12.
  Definition loc_115 : location_info := LocationInfo file_1 155 2 155 22.
  Definition loc_116 : location_info := LocationInfo file_1 156 2 167 3.
  Definition loc_117 : location_info := LocationInfo file_1 169 2 169 11.
  Definition loc_118 : location_info := LocationInfo file_1 169 9 169 10.
  Definition loc_119 : location_info := LocationInfo file_1 169 9 169 10.
  Definition loc_120 : location_info := LocationInfo file_1 156 17 167 3.
  Definition loc_121 : location_info := LocationInfo file_1 156 18 166 26.
  Definition loc_123 : location_info := LocationInfo file_1 161 10 166 26.
  Definition loc_125 : location_info := LocationInfo file_1 161 13 166 11.
  Definition loc_126 : location_info := LocationInfo file_1 161 15 161 19.
  Definition loc_127 : location_info := LocationInfo file_1 161 19 162 14.
  Definition loc_129 : location_info := LocationInfo file_1 162 10 162 14.
  Definition loc_130 : location_info := LocationInfo file_1 162 14 163 14.
  Definition loc_132 : location_info := LocationInfo file_1 163 10 163 14.
  Definition loc_133 : location_info := LocationInfo file_1 163 14 164 14.
  Definition loc_135 : location_info := LocationInfo file_1 164 10 164 14.
  Definition loc_136 : location_info := LocationInfo file_1 165 12 165 16.
  Definition loc_137 : location_info := LocationInfo file_1 165 14 165 15.
  Definition loc_138 : location_info := LocationInfo file_1 165 12 165 16.
  Definition loc_139 : location_info := LocationInfo file_1 165 12 165 16.
  Definition loc_140 : location_info := LocationInfo file_1 165 14 165 15.
  Definition loc_142 : location_info := LocationInfo file_1 164 10 164 11.
  Definition loc_143 : location_info := LocationInfo file_1 163 10 163 11.
  Definition loc_144 : location_info := LocationInfo file_1 162 10 162 11.
  Definition loc_145 : location_info := LocationInfo file_1 161 15 161 16.
  Definition loc_146 : location_info := LocationInfo file_1 166 19 166 24.
  Definition loc_147 : location_info := LocationInfo file_1 166 19 166 20.
  Definition loc_148 : location_info := LocationInfo file_1 166 19 166 20.
  Definition loc_149 : location_info := LocationInfo file_1 166 23 166 24.
  Definition loc_150 : location_info := LocationInfo file_1 156 10 156 15.
  Definition loc_151 : location_info := LocationInfo file_1 156 10 156 11.
  Definition loc_152 : location_info := LocationInfo file_1 156 10 156 11.
  Definition loc_153 : location_info := LocationInfo file_1 156 14 156 15.
  Definition loc_154 : location_info := LocationInfo file_1 155 10 155 21.
  Definition loc_155 : location_info := LocationInfo file_1 155 10 155 17.
  Definition loc_156 : location_info := LocationInfo file_1 155 11 155 12.
  Definition loc_157 : location_info := LocationInfo file_1 155 11 155 12.
  Definition loc_158 : location_info := LocationInfo file_1 155 15 155 16.
  Definition loc_159 : location_info := LocationInfo file_1 155 20 155 21.
  Definition loc_162 : location_info := LocationInfo file_1 153 10 153 11.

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

  (* Definition of function [test_switch]. *)
  Definition impl_test_switch : function := {|
    f_args := [
      ("i", it_layout i32)
    ];
    f_local_vars := [
      ("o", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "o" <-{ IntOp i32 }
          LocInfoE loc_35 (use{IntOp i32} (LocInfoE loc_36 ("i"))) ;
        locinfo: loc_12 ;
        Switch i32
          (LocInfoE loc_33 (use{IntOp i32} (LocInfoE loc_34 ("i"))))
          (
            <[ 0 := 0%nat ]> $
            <[ 1 := 1%nat ]> $
            <[ 2 := 2%nat ]> $
            <[ 3 := 3%nat ]> ∅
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
      ]> $
      <[ "#1" :=
        locinfo: loc_13 ;
        Return (LocInfoE loc_14 (use{IntOp i32} (LocInfoE loc_15 ("o"))))
      ]> $
      <[ "#2" :=
        locinfo: loc_19 ;
        LocInfoE loc_32 ("o") <-{ IntOp i32 }
          LocInfoE loc_19 ((LocInfoE loc_19 (use{IntOp i32} (LocInfoE loc_32 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_19 (i2v 1 i32))) ;
        locinfo: loc_20 ;
        Goto "#3"
      ]> $
      <[ "#3" :=
        locinfo: loc_22 ;
        LocInfoE loc_31 ("o") <-{ IntOp i32 }
          LocInfoE loc_22 ((LocInfoE loc_22 (use{IntOp i32} (LocInfoE loc_31 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_22 (i2v 1 i32))) ;
        locinfo: loc_23 ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        locinfo: loc_25 ;
        LocInfoE loc_30 ("o") <-{ IntOp i32 }
          LocInfoE loc_25 ((LocInfoE loc_25 (use{IntOp i32} (LocInfoE loc_30 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_25 (i2v 1 i32))) ;
        locinfo: loc_26 ;
        Goto "#5"
      ]> $
      <[ "#5" :=
        locinfo: loc_28 ;
        LocInfoE loc_29 ("o") <-{ IntOp i32 }
          LocInfoE loc_28 ((LocInfoE loc_28 (use{IntOp i32} (LocInfoE loc_29 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_28 (i2v 1 i32))) ;
        locinfo: loc_13 ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        locinfo: loc_13 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [test_switch_default]. *)
  Definition impl_test_switch_default : function := {|
    f_args := [
      ("i", it_layout i32)
    ];
    f_local_vars := [
      ("o", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "o" <-{ IntOp i32 }
          LocInfoE loc_69 (use{IntOp i32} (LocInfoE loc_70 ("i"))) ;
        locinfo: loc_42 ;
        Switch i32
          (LocInfoE loc_67 (use{IntOp i32} (LocInfoE loc_68 ("i"))))
          (
            <[ 0 := 0%nat ]> $
            <[ 1 := 1%nat ]> $
            <[ 2 := 2%nat ]> $
            <[ 3 := 3%nat ]> ∅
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
      ]> $
      <[ "#1" :=
        locinfo: loc_43 ;
        Return (LocInfoE loc_44 (use{IntOp i32} (LocInfoE loc_45 ("o"))))
      ]> $
      <[ "#2" :=
        locinfo: loc_49 ;
        LocInfoE loc_66 ("o") <-{ IntOp i32 }
          LocInfoE loc_49 ((LocInfoE loc_49 (use{IntOp i32} (LocInfoE loc_66 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_49 (i2v 1 i32))) ;
        locinfo: loc_50 ;
        Goto "#3"
      ]> $
      <[ "#3" :=
        locinfo: loc_52 ;
        LocInfoE loc_65 ("o") <-{ IntOp i32 }
          LocInfoE loc_52 ((LocInfoE loc_52 (use{IntOp i32} (LocInfoE loc_65 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_52 (i2v 1 i32))) ;
        locinfo: loc_53 ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        locinfo: loc_55 ;
        LocInfoE loc_64 ("o") <-{ IntOp i32 }
          LocInfoE loc_55 ((LocInfoE loc_55 (use{IntOp i32} (LocInfoE loc_64 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_55 (i2v 1 i32))) ;
        locinfo: loc_56 ;
        Goto "#5"
      ]> $
      <[ "#5" :=
        locinfo: loc_58 ;
        LocInfoE loc_63 ("o") <-{ IntOp i32 }
          LocInfoE loc_58 ((LocInfoE loc_58 (use{IntOp i32} (LocInfoE loc_63 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_58 (i2v 1 i32))) ;
        locinfo: loc_59 ;
        Goto "#6"
      ]> $
      <[ "#6" :=
        locinfo: loc_61 ;
        LocInfoE loc_62 ("o") <-{ IntOp i32 }
          LocInfoE loc_61 ((LocInfoE loc_61 (use{IntOp i32} (LocInfoE loc_62 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_61 (i2v 1 i32))) ;
        locinfo: loc_43 ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        locinfo: loc_43 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [incr_less_than_5]. *)
  Definition impl_incr_less_than_5 : function := {|
    f_args := [
      ("i", it_layout i32)
    ];
    f_local_vars := [
      ("o", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "o" <-{ IntOp i32 }
          LocInfoE loc_108 (use{IntOp i32} (LocInfoE loc_109 ("i"))) ;
        locinfo: loc_76 ;
        Switch i32
          (LocInfoE loc_106 (use{IntOp i32} (LocInfoE loc_107 ("i"))))
          (
            <[ 0 := 0%nat ]> $
            <[ 1 := 1%nat ]> $
            <[ 2 := 2%nat ]> $
            <[ 3 := 3%nat ]> $
            <[ 4 := 4%nat ]> ∅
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
      ]> $
      <[ "#1" :=
        locinfo: loc_77 ;
        Return (LocInfoE loc_78 (use{IntOp i32} (LocInfoE loc_79 ("o"))))
      ]> $
      <[ "#2" :=
        locinfo: loc_83 ;
        LocInfoE loc_105 ("o") <-{ IntOp i32 }
          LocInfoE loc_83 ((LocInfoE loc_83 (use{IntOp i32} (LocInfoE loc_105 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_83 (i2v 1 i32))) ;
        locinfo: loc_77 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        locinfo: loc_87 ;
        LocInfoE loc_104 ("o") <-{ IntOp i32 }
          LocInfoE loc_87 ((LocInfoE loc_87 (use{IntOp i32} (LocInfoE loc_104 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_87 (i2v 1 i32))) ;
        locinfo: loc_77 ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        locinfo: loc_91 ;
        LocInfoE loc_103 ("o") <-{ IntOp i32 }
          LocInfoE loc_91 ((LocInfoE loc_91 (use{IntOp i32} (LocInfoE loc_103 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_91 (i2v 1 i32))) ;
        locinfo: loc_77 ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        locinfo: loc_95 ;
        LocInfoE loc_102 ("o") <-{ IntOp i32 }
          LocInfoE loc_95 ((LocInfoE loc_95 (use{IntOp i32} (LocInfoE loc_102 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_95 (i2v 1 i32))) ;
        locinfo: loc_77 ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        locinfo: loc_99 ;
        LocInfoE loc_101 ("o") <-{ IntOp i32 }
          LocInfoE loc_99 ((LocInfoE loc_99 (use{IntOp i32} (LocInfoE loc_101 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_99 (i2v 1 i32))) ;
        locinfo: loc_77 ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        locinfo: loc_77 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [duffs_identity]. *)
  Definition impl_duffs_identity : function := {|
    f_args := [
      ("i", it_layout i32)
    ];
    f_local_vars := [
      ("o", it_layout i32);
      ("n", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "o" <-{ IntOp i32 } LocInfoE loc_162 (i2v 0 i32) ;
        "n" <-{ IntOp i32 }
          LocInfoE loc_154 ((LocInfoE loc_155 ((LocInfoE loc_156 (use{IntOp i32} (LocInfoE loc_157 ("i")))) +{IntOp i32, IntOp i32} (LocInfoE loc_158 (i2v 3 i32)))) /{IntOp i32, IntOp i32} (LocInfoE loc_159 (i2v 4 i32))) ;
        locinfo: loc_116 ;
        Switch i32
          (LocInfoE loc_150 ((LocInfoE loc_151 (use{IntOp i32} (LocInfoE loc_152 ("i")))) %{IntOp i32, IntOp i32} (LocInfoE loc_153 (i2v 4 i32))))
          (
            <[ 0 := 0%nat ]> $
            <[ 3 := 1%nat ]> $
            <[ 2 := 2%nat ]> $
            <[ 1 := 3%nat ]> ∅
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
      ]> $
      <[ "#1" :=
        locinfo: loc_117 ;
        Return (LocInfoE loc_118 (use{IntOp i32} (LocInfoE loc_119 ("o"))))
      ]> $
      <[ "#2" :=
        locinfo: loc_123 ;
        Goto "#6"
      ]> $
      <[ "#3" :=
        locinfo: loc_129 ;
        LocInfoE loc_144 ("o") <-{ IntOp i32 }
          LocInfoE loc_129 ((LocInfoE loc_129 (use{IntOp i32} (LocInfoE loc_144 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_129 (i2v 1 i32))) ;
        locinfo: loc_130 ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        locinfo: loc_132 ;
        LocInfoE loc_143 ("o") <-{ IntOp i32 }
          LocInfoE loc_132 ((LocInfoE loc_132 (use{IntOp i32} (LocInfoE loc_143 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_132 (i2v 1 i32))) ;
        locinfo: loc_133 ;
        Goto "#8"
      ]> $
      <[ "#5" :=
        locinfo: loc_146 ;
        if{IntOp i32, None}: LocInfoE loc_146 ((LocInfoE loc_147 (use{IntOp i32} (LocInfoE loc_148 ("n")))) >{IntOp i32, IntOp i32, i32} (LocInfoE loc_149 (i2v 0 i32)))
        then
        locinfo: loc_123 ;
          Goto "#6"
        else
        locinfo: loc_117 ;
          Goto "#7"
      ]> $
      <[ "#6" :=
        locinfo: loc_126 ;
        LocInfoE loc_145 ("o") <-{ IntOp i32 }
          LocInfoE loc_126 ((LocInfoE loc_126 (use{IntOp i32} (LocInfoE loc_145 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_126 (i2v 1 i32))) ;
        locinfo: loc_127 ;
        Goto "#3"
      ]> $
      <[ "#7" :=
        locinfo: loc_117 ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        locinfo: loc_135 ;
        LocInfoE loc_142 ("o") <-{ IntOp i32 }
          LocInfoE loc_135 ((LocInfoE loc_135 (use{IntOp i32} (LocInfoE loc_142 ("o")))) +{IntOp i32, IntOp i32} (LocInfoE loc_135 (i2v 1 i32))) ;
        locinfo: loc_136 ;
        LocInfoE loc_137 ("n") <-{ IntOp i32 }
          LocInfoE loc_138 ((LocInfoE loc_139 (use{IntOp i32} (LocInfoE loc_140 ("n")))) -{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        Goto "#5"
      ]> $
      <[ "#9" :=
        locinfo: loc_117 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.
End code.
