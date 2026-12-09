import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace ExampleProject.src.example.generated_code
/- Generated from [src/example.c]. -/
section code
  def file_0 : String := "src/example.c"
  def loc_2 : location_info := LocationInfo file_0 11 2 11 25
  def loc_3 : location_info := LocationInfo file_0 12 2 12 15
  def loc_4 : location_info := LocationInfo file_0 12 9 12 14
  def loc_5 : location_info := LocationInfo file_0 12 9 12 10
  def loc_6 : location_info := LocationInfo file_0 12 9 12 10
  def loc_7 : location_info := LocationInfo file_0 12 13 12 14
  def loc_8 : location_info := LocationInfo file_0 12 13 12 14
  def loc_9 : location_info := LocationInfo file_0 11 19 11 24
  def loc_10 : location_info := LocationInfo file_0 11 19 11 20
  def loc_11 : location_info := LocationInfo file_0 11 19 11 20
  def loc_12 : location_info := LocationInfo file_0 11 23 11 24
  def loc_13 : location_info := LocationInfo file_0 11 23 11 24
  def loc_18 : location_info := LocationInfo file_0 17 2 17 17
  def loc_19 : location_info := LocationInfo file_0 19 2 19 20
  def loc_20 : location_info := LocationInfo file_0 20 2 20 18
  def loc_21 : location_info := LocationInfo file_0 22 2 22 20
  def loc_22 : location_info := LocationInfo file_0 23 2 23 19
  def loc_23 : location_info := LocationInfo file_0 25 2 25 11
  def loc_24 : location_info := LocationInfo file_0 25 9 25 10
  def loc_25 : location_info := LocationInfo file_0 23 9 23 17
  def loc_26 : location_info := LocationInfo file_0 23 9 23 10
  def loc_27 : location_info := LocationInfo file_0 23 9 23 10
  def loc_28 : location_info := LocationInfo file_0 23 14 23 17
  def loc_29 : location_info := LocationInfo file_0 22 2 22 3
  def loc_30 : location_info := LocationInfo file_0 22 6 22 19
  def loc_31 : location_info := LocationInfo file_0 22 6 22 10
  def loc_32 : location_info := LocationInfo file_0 22 6 22 10
  def loc_33 : location_info := LocationInfo file_0 22 11 22 12
  def loc_34 : location_info := LocationInfo file_0 22 11 22 12
  def loc_35 : location_info := LocationInfo file_0 22 14 22 15
  def loc_36 : location_info := LocationInfo file_0 22 14 22 15
  def loc_37 : location_info := LocationInfo file_0 22 17 22 18
  def loc_38 : location_info := LocationInfo file_0 22 17 22 18
  def loc_39 : location_info := LocationInfo file_0 20 9 20 16
  def loc_40 : location_info := LocationInfo file_0 20 9 20 10
  def loc_41 : location_info := LocationInfo file_0 20 9 20 10
  def loc_42 : location_info := LocationInfo file_0 20 14 20 16
  def loc_43 : location_info := LocationInfo file_0 19 2 19 3
  def loc_44 : location_info := LocationInfo file_0 19 6 19 19
  def loc_45 : location_info := LocationInfo file_0 19 6 19 10
  def loc_46 : location_info := LocationInfo file_0 19 6 19 10
  def loc_47 : location_info := LocationInfo file_0 19 11 19 12
  def loc_48 : location_info := LocationInfo file_0 19 14 19 15
  def loc_49 : location_info := LocationInfo file_0 19 17 19 18

  /- Definition of function [add3]. -/
  def impl_add3 : function := {
    f_args := [
      ("x", it_layout u32),
      ("y", it_layout u32),
      ("z", it_layout u32)
    ],
    f_local_vars := [
      ("r", it_layout u32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        "r" <-{ IntOp u32 }
          LocInfoE loc_9 ((LocInfoE loc_10 (use{IntOp u32} (LocInfoE loc_11 ("x")))) +{IntOp u32, IntOp u32} (LocInfoE loc_12 (use{IntOp u32} (LocInfoE loc_13 ("y"))))) ;
        locinfo: loc_3 ;
        Return (LocInfoE loc_4 ((LocInfoE loc_5 (use{IntOp u32} (LocInfoE loc_6 ("r")))) +{IntOp u32, IntOp u32} (LocInfoE loc_7 (use{IntOp u32} (LocInfoE loc_8 ("z"))))))
      ]> ∅
    )
  }

  /- Definition of function [main]. -/
  def impl_main (global_add3 : loc): function := {
    f_args := [
    ],
    f_local_vars := [
      ("a", it_layout u32)
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_19 ;
        LocInfoE loc_43 ("a") <-{ IntOp u32 }
          LocInfoE loc_44 (Call (LocInfoE loc_46 (global_add3)) [ LocInfoE loc_47 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_47 (i2v 1 i32))) ,
          LocInfoE loc_48 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_48 (i2v 2 i32))) ,
          LocInfoE loc_49 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_49 (i2v 3 i32))) ]) ;
        locinfo: loc_20 ;
        assert{IntOp i32}: (LocInfoE loc_39 ((LocInfoE loc_40 (use{IntOp u32} (LocInfoE loc_41 ("a")))) ={IntOp u32, IntOp u32, i32} (LocInfoE loc_42 (i2v 6 u32)))) ;
        locinfo: loc_21 ;
        LocInfoE loc_29 ("a") <-{ IntOp u32 }
          LocInfoE loc_30 (Call (LocInfoE loc_32 (global_add3)) [ LocInfoE loc_33 (use{IntOp u32} (LocInfoE loc_34 ("a"))) ,
          LocInfoE loc_35 (use{IntOp u32} (LocInfoE loc_36 ("a"))) ,
          LocInfoE loc_37 (use{IntOp u32} (LocInfoE loc_38 ("a"))) ]) ;
        locinfo: loc_22 ;
        assert{IntOp i32}: (LocInfoE loc_25 ((LocInfoE loc_26 (use{IntOp u32} (LocInfoE loc_27 ("a")))) ={IntOp u32, IntOp u32, i32} (LocInfoE loc_28 (i2v 18 u32)))) ;
        locinfo: loc_23 ;
        Return (LocInfoE loc_24 (i2v 0 i32))
      ]> ∅
    )
  }
end code
end ExampleProject.src.example.generated_code
