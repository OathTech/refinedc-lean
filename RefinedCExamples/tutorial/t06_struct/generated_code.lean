import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t06_struct.generated_code
/- Generated from [tutorial/t06_struct.c]. -/
section code
  def file_0 : String := "tutorial/t06_struct.c"
  def loc_2 : location_info := LocationInfo file_0 23 2 23 50
  def loc_3 : location_info := LocationInfo file_0 23 9 23 49
  def loc_4 : location_info := LocationInfo file_0 23 9 23 49
  def loc_6 : location_info := LocationInfo file_0 23 30 23 31
  def loc_7 : location_info := LocationInfo file_0 23 30 23 31
  def loc_8 : location_info := LocationInfo file_0 23 38 23 39
  def loc_9 : location_info := LocationInfo file_0 23 38 23 39
  def loc_10 : location_info := LocationInfo file_0 23 46 23 47
  def loc_11 : location_info := LocationInfo file_0 23 46 23 47
  def loc_14 : location_info := LocationInfo file_0 30 2 30 30
  def loc_15 : location_info := LocationInfo file_0 31 2 31 11
  def loc_16 : location_info := LocationInfo file_0 31 9 31 10
  def loc_17 : location_info := LocationInfo file_0 31 9 31 10
  def loc_19 : location_info := LocationInfo file_0 30 26 30 27
  def loc_20 : location_info := LocationInfo file_0 30 26 30 27
  def loc_27 : location_info := LocationInfo file_0 38 2 38 35
  def loc_28 : location_info := LocationInfo file_0 38 9 38 34
  def loc_29 : location_info := LocationInfo file_0 38 9 38 34
  def loc_32 : location_info := LocationInfo file_0 38 31 38 32
  def loc_33 : location_info := LocationInfo file_0 38 31 38 32
  def loc_37 : location_info := LocationInfo file_0 45 2 45 17
  def loc_38 : location_info := LocationInfo file_0 46 2 46 31
  def loc_39 : location_info := LocationInfo file_0 47 2 47 11
  def loc_40 : location_info := LocationInfo file_0 47 9 47 10
  def loc_41 : location_info := LocationInfo file_0 47 9 47 10
  def loc_42 : location_info := LocationInfo file_0 46 2 46 3
  def loc_43 : location_info := LocationInfo file_0 46 6 46 30
  def loc_44 : location_info := LocationInfo file_0 46 6 46 30
  def loc_48 : location_info := LocationInfo file_0 46 27 46 28
  def loc_49 : location_info := LocationInfo file_0 46 27 46 28
  def loc_52 : location_info := LocationInfo file_0 54 2 54 13
  def loc_53 : location_info := LocationInfo file_0 54 9 54 12
  def loc_54 : location_info := LocationInfo file_0 54 9 54 12
  def loc_55 : location_info := LocationInfo file_0 54 9 54 10
  def loc_58 : location_info := LocationInfo file_0 61 2 61 13
  def loc_59 : location_info := LocationInfo file_0 61 2 61 8
  def loc_60 : location_info := LocationInfo file_0 61 2 61 6
  def loc_61 : location_info := LocationInfo file_0 61 4 61 5
  def loc_62 : location_info := LocationInfo file_0 61 4 61 5
  def loc_63 : location_info := LocationInfo file_0 61 11 61 12
  def loc_64 : location_info := LocationInfo file_0 61 11 61 12
  def loc_67 : location_info := LocationInfo file_0 68 2 68 13
  def loc_68 : location_info := LocationInfo file_0 68 2 68 8
  def loc_69 : location_info := LocationInfo file_0 68 2 68 6
  def loc_70 : location_info := LocationInfo file_0 68 4 68 5
  def loc_71 : location_info := LocationInfo file_0 68 4 68 5
  def loc_72 : location_info := LocationInfo file_0 68 11 68 12
  def loc_73 : location_info := LocationInfo file_0 68 11 68 12
  def loc_76 : location_info := LocationInfo file_0 75 2 75 13
  def loc_77 : location_info := LocationInfo file_0 75 2 75 8
  def loc_78 : location_info := LocationInfo file_0 75 2 75 6
  def loc_79 : location_info := LocationInfo file_0 75 4 75 5
  def loc_80 : location_info := LocationInfo file_0 75 4 75 5
  def loc_81 : location_info := LocationInfo file_0 75 11 75 12
  def loc_82 : location_info := LocationInfo file_0 75 11 75 12
  def loc_85 : location_info := LocationInfo file_0 80 2 80 41
  def loc_86 : location_info := LocationInfo file_0 80 9 80 39
  def loc_87 : location_info := LocationInfo file_0 80 9 80 25
  def loc_88 : location_info := LocationInfo file_0 80 9 80 16
  def loc_89 : location_info := LocationInfo file_0 80 9 80 16
  def loc_90 : location_info := LocationInfo file_0 80 17 80 24
  def loc_91 : location_info := LocationInfo file_0 80 17 80 21
  def loc_92 : location_info := LocationInfo file_0 80 17 80 21
  def loc_93 : location_info := LocationInfo file_0 80 22 80 23
  def loc_94 : location_info := LocationInfo file_0 80 29 80 39
  def loc_95 : location_info := LocationInfo file_0 80 38 80 39

  /- Definition of struct [color]. -/
  def struct_color : struct_layout := {
    sl_members := [
      (some "r", it_layout u8),
      (some "g", it_layout u8),
      (some "b", it_layout u8)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [rgb]. -/
  def impl_rgb : function := {
    f_args := [
      ("r", it_layout u8),
      ("g", it_layout u8),
      ("b", it_layout u8)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        Return (StructInit struct_color [
                  ("r", (LocInfoE loc_6 (use{IntOp u8} (LocInfoE loc_7 ("r"))) : expr)) ,
                  ("g", (LocInfoE loc_8 (use{IntOp u8} (LocInfoE loc_9 ("g"))) : expr)) ,
                  ("b", (LocInfoE loc_10 (use{IntOp u8} (LocInfoE loc_11 ("b"))) : expr))
                ])
      ]> ∅
    )
  }

  /- Definition of function [red]. -/
  def impl_red : function := {
    f_args := [
      ("r", it_layout u8)
    ],
    f_local_vars := [
      ("c", layout_of struct_color)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "c" <-{ StructOp struct_color ([ IntOp u8 , IntOp u8 , IntOp u8 ]) }
          StructInit struct_color [
            ("r", (LocInfoE loc_19 (use{IntOp u8} (LocInfoE loc_20 ("r"))) : expr)) ,
            ("g", (UnOp (CastOp <| IntOp u8) (IntOp i32) (i2v 0 i32) : expr)) ,
            ("b", (UnOp (CastOp <| IntOp u8) (IntOp i32) (i2v 0 i32) : expr))
          ] ;
        locinfo: loc_15 ;
        Return (LocInfoE loc_16 (use{StructOp struct_color ([ IntOp u8 , IntOp u8 , IntOp u8 ])} (LocInfoE loc_17 ("c"))))
      ]> ∅
    )
  }

  /- Definition of function [green]. -/
  def impl_green : function := {
    f_args := [
      ("g", it_layout u8)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_27 ;
        Return (StructInit struct_color [
                  ("r", (UnOp (CastOp <| IntOp u8) (IntOp i32) (i2v 0 i32) : expr)) ,
                  ("g", (LocInfoE loc_32 (use{IntOp u8} (LocInfoE loc_33 ("g"))) : expr)) ,
                  ("b", (UnOp (CastOp <| IntOp u8) (IntOp i32) (i2v 0 i32) : expr))
                ])
      ]> ∅
    )
  }

  /- Definition of function [blue]. -/
  def impl_blue : function := {
    f_args := [
      ("b", it_layout u8)
    ],
    f_local_vars := [
      ("c", layout_of struct_color)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_38 ;
        LocInfoE loc_42 ("c") <-{ StructOp struct_color ([ IntOp u8 , IntOp u8 , IntOp u8 ]) }
          StructInit struct_color [
            ("r", (UnOp (CastOp <| IntOp u8) (IntOp i32) (i2v 0 i32) : expr)) ,
            ("g", (UnOp (CastOp <| IntOp u8) (IntOp i32) (i2v 0 i32) : expr)) ,
            ("b", (LocInfoE loc_48 (use{IntOp u8} (LocInfoE loc_49 ("b"))) : expr))
          ] ;
        locinfo: loc_39 ;
        Return (LocInfoE loc_40 (use{StructOp struct_color ([ IntOp u8 , IntOp u8 , IntOp u8 ])} (LocInfoE loc_41 ("c"))))
      ]> ∅
    )
  }

  /- Definition of function [getblue]. -/
  def impl_getblue : function := {
    f_args := [
      ("b", layout_of struct_color)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_52 ;
        Return (LocInfoE loc_53 (use{IntOp u8} (LocInfoE loc_54 ((LocInfoE loc_55 ("b")) at{struct_color} "b"))))
      ]> ∅
    )
  }

  /- Definition of function [set_red]. -/
  def impl_set_red : function := {
    f_args := [
      ("c", void*),
      ("r", it_layout u8)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_58 ;
        LocInfoE loc_59 ((LocInfoE loc_61 (!{PtrOp} (LocInfoE loc_62 ("c")))) at{struct_color} "r") <-{ IntOp u8 }
          LocInfoE loc_63 (use{IntOp u8} (LocInfoE loc_64 ("r"))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [set_green]. -/
  def impl_set_green : function := {
    f_args := [
      ("c", void*),
      ("g", it_layout u8)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_67 ;
        LocInfoE loc_68 ((LocInfoE loc_70 (!{PtrOp} (LocInfoE loc_71 ("c")))) at{struct_color} "g") <-{ IntOp u8 }
          LocInfoE loc_72 (use{IntOp u8} (LocInfoE loc_73 ("g"))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [set_blue]. -/
  def impl_set_blue : function := {
    f_args := [
      ("c", void*),
      ("b", it_layout u8)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_76 ;
        LocInfoE loc_77 ((LocInfoE loc_79 (!{PtrOp} (LocInfoE loc_80 ("c")))) at{struct_color} "b") <-{ IntOp u8 }
          LocInfoE loc_81 (use{IntOp u8} (LocInfoE loc_82 ("b"))) ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [argtest]. -/
  def impl_argtest (global_blue global_getblue : loc): function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_85 ;
        assert{IntOp i32}: (LocInfoE loc_86 ((LocInfoE loc_87 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_87 (Call (LocInfoE loc_89 (global_getblue)) [ LocInfoE loc_90 (Call (LocInfoE loc_92 (global_blue)) [ LocInfoE loc_93 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_93 (i2v 5 i32))) ]) ])))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_94 (UnOp (CastOp <| IntOp i32) (IntOp u8) (LocInfoE loc_94 (UnOp (CastOp <| IntOp u8) (IntOp i32) (LocInfoE loc_95 (i2v 5 i32)))))))) ;
        Return (VOID)
      ]> ∅
    )
  }
end code
end RefinedCExamples.tutorial.t06_struct.generated_code
