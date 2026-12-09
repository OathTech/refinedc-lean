import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.libxml2.surface.buffer_core.generated_code
/- Generated from [libxml2/surface/buffer_core.c]. -/
/- The source is taken from libxml2 v2.15.4 and keeps libxml2's terms (MIT; dict.c's own notice): see RefinedCExamples/libxml2/LICENSE.md and docs/licenses/libxml2-Copyright.txt. -/
section code
  def file_0 : String := "libxml2/surface/buffer_core.c"
  def loc_2 : location_info := LocationInfo file_0 90 4 91 18
  def loc_3 : location_info := LocationInfo file_0 92 4 93 18
  def loc_4 : location_info := LocationInfo file_0 95 4 96 18
  def loc_5 : location_info := LocationInfo file_0 98 4 98 20
  def loc_6 : location_info := LocationInfo file_0 99 4 99 24
  def loc_7 : location_info := LocationInfo file_0 100 4 100 21
  def loc_8 : location_info := LocationInfo file_0 102 4 102 16
  def loc_9 : location_info := LocationInfo file_0 102 10 102 15
  def loc_10 : location_info := LocationInfo file_0 102 10 102 15
  def loc_11 : location_info := LocationInfo file_0 100 4 100 13
  def loc_12 : location_info := LocationInfo file_0 100 4 100 7
  def loc_13 : location_info := LocationInfo file_0 100 4 100 7
  def loc_14 : location_info := LocationInfo file_0 100 4 100 21
  def loc_15 : location_info := LocationInfo file_0 100 4 100 21
  def loc_16 : location_info := LocationInfo file_0 100 4 100 13
  def loc_17 : location_info := LocationInfo file_0 100 4 100 7
  def loc_18 : location_info := LocationInfo file_0 100 4 100 7
  def loc_19 : location_info := LocationInfo file_0 100 17 100 20
  def loc_20 : location_info := LocationInfo file_0 100 17 100 20
  def loc_21 : location_info := LocationInfo file_0 99 4 99 16
  def loc_22 : location_info := LocationInfo file_0 99 4 99 7
  def loc_23 : location_info := LocationInfo file_0 99 4 99 7
  def loc_24 : location_info := LocationInfo file_0 99 4 99 24
  def loc_25 : location_info := LocationInfo file_0 99 4 99 24
  def loc_26 : location_info := LocationInfo file_0 99 4 99 16
  def loc_27 : location_info := LocationInfo file_0 99 4 99 7
  def loc_28 : location_info := LocationInfo file_0 99 4 99 7
  def loc_29 : location_info := LocationInfo file_0 99 20 99 23
  def loc_30 : location_info := LocationInfo file_0 99 20 99 23
  def loc_31 : location_info := LocationInfo file_0 98 4 98 12
  def loc_32 : location_info := LocationInfo file_0 98 4 98 7
  def loc_33 : location_info := LocationInfo file_0 98 4 98 7
  def loc_34 : location_info := LocationInfo file_0 98 4 98 20
  def loc_35 : location_info := LocationInfo file_0 98 4 98 20
  def loc_36 : location_info := LocationInfo file_0 98 4 98 12
  def loc_37 : location_info := LocationInfo file_0 98 4 98 7
  def loc_38 : location_info := LocationInfo file_0 98 4 98 7
  def loc_39 : location_info := LocationInfo file_0 98 16 98 19
  def loc_40 : location_info := LocationInfo file_0 98 16 98 19
  def loc_41 : location_info := LocationInfo file_0 96 8 96 18
  def loc_42 : location_info := LocationInfo file_0 96 14 96 17
  def loc_43 : location_info := LocationInfo file_0 95 4 96 18
  def loc_44 : location_info := LocationInfo file_0 95 8 95 22
  def loc_45 : location_info := LocationInfo file_0 95 8 95 11
  def loc_46 : location_info := LocationInfo file_0 95 8 95 11
  def loc_47 : location_info := LocationInfo file_0 95 14 95 22
  def loc_48 : location_info := LocationInfo file_0 95 14 95 22
  def loc_49 : location_info := LocationInfo file_0 95 14 95 17
  def loc_50 : location_info := LocationInfo file_0 95 14 95 17
  def loc_51 : location_info := LocationInfo file_0 93 8 93 18
  def loc_52 : location_info := LocationInfo file_0 93 14 93 17
  def loc_53 : location_info := LocationInfo file_0 92 4 93 18
  def loc_54 : location_info := LocationInfo file_0 92 8 92 16
  def loc_55 : location_info := LocationInfo file_0 92 8 92 11
  def loc_56 : location_info := LocationInfo file_0 92 8 92 11
  def loc_57 : location_info := LocationInfo file_0 92 15 92 16
  def loc_58 : location_info := LocationInfo file_0 91 8 91 18
  def loc_59 : location_info := LocationInfo file_0 91 14 91 17
  def loc_60 : location_info := LocationInfo file_0 90 4 91 18
  def loc_61 : location_info := LocationInfo file_0 90 8 90 77
  def loc_62 : location_info := LocationInfo file_0 90 8 90 31
  def loc_63 : location_info := LocationInfo file_0 90 9 90 12
  def loc_64 : location_info := LocationInfo file_0 90 9 90 12
  def loc_65 : location_info := LocationInfo file_0 90 16 90 30
  def loc_66 : location_info := LocationInfo file_0 90 35 90 77
  def loc_67 : location_info := LocationInfo file_0 90 37 90 49
  def loc_68 : location_info := LocationInfo file_0 90 37 90 49
  def loc_69 : location_info := LocationInfo file_0 90 37 90 42
  def loc_70 : location_info := LocationInfo file_0 90 37 90 42
  def loc_71 : location_info := LocationInfo file_0 90 52 90 75
  def loc_72 : location_info := LocationInfo file_0 90 53 90 62
  def loc_73 : location_info := LocationInfo file_0 90 54 90 56
  def loc_74 : location_info := LocationInfo file_0 90 60 90 61
  def loc_75 : location_info := LocationInfo file_0 90 65 90 74
  def loc_76 : location_info := LocationInfo file_0 90 66 90 68
  def loc_77 : location_info := LocationInfo file_0 90 72 90 73

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of struct [_xmlBuf]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct__xmlBuf : struct_layout := {
    sl_members := [
      (some "content", void*),
      (some "mem", void*),
      (some "use", it_layout size_t),
      (some "size", it_layout size_t),
      (some "maxSize", it_layout size_t),
      (some "flags", it_layout u32),
      (none, Layout 4 0)
    ],
    sl_nodup := by decide, sl_size := by decide, sl_fields_aligned := by decide
  }

  /- Definition of function [xmlBufShrink]. -/
  def impl_xmlBufShrink : function := {
    f_args := [
      ("buf", void*),
      ("len", it_layout size_t)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_61 ;
        if{IntOp i32, some "#1"}: LocInfoE loc_61 ((LocInfoE loc_62 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_62 ((LocInfoE loc_63 (use{PtrOp} (LocInfoE loc_64 ("buf")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_65 (NULL)))))) ||{IntOp u32, IntOp u32, i32} (LocInfoE loc_66 ((LocInfoE loc_67 (use{IntOp u32} (LocInfoE loc_68 ((LocInfoE loc_69 (!{PtrOp} (LocInfoE loc_70 ("buf")))) at{struct__xmlBuf} "flags")))) &{IntOp u32, IntOp u32} (LocInfoE loc_71 ((LocInfoE loc_72 ((LocInfoE loc_73 (i2v 1 u32)) <<{IntOp u32, IntOp u32} (LocInfoE loc_74 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_74 (i2v 0 i32)))))) |{IntOp u32, IntOp u32} (LocInfoE loc_75 ((LocInfoE loc_76 (i2v 1 u32)) <<{IntOp u32, IntOp u32} (LocInfoE loc_77 (UnOp (CastOp <| IntOp u32) (IntOp i32) (LocInfoE loc_77 (i2v 1 i32)))))))))))
        then
        locinfo: loc_58 ;
          Goto "#8"
        else
        locinfo: loc_54 ;
          Goto "#9"
      ]> (
      <[ "#1" :=
        locinfo: loc_54 ;
        if{IntOp i32, some "#2"}: LocInfoE loc_54 ((LocInfoE loc_55 (use{IntOp size_t} (LocInfoE loc_56 ("len")))) ={IntOp size_t, IntOp size_t, i32} (LocInfoE loc_57 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_57 (i2v 0 i32)))))
        then
        locinfo: loc_51 ;
          Goto "#6"
        else
        locinfo: loc_44 ;
          Goto "#7"
      ]> (
      <[ "#2" :=
        locinfo: loc_44 ;
        if{IntOp i32, some "#3"}: LocInfoE loc_44 ((LocInfoE loc_45 (use{IntOp size_t} (LocInfoE loc_46 ("len")))) >{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_47 (use{IntOp size_t} (LocInfoE loc_48 ((LocInfoE loc_49 (!{PtrOp} (LocInfoE loc_50 ("buf")))) at{struct__xmlBuf} "use")))))
        then
        locinfo: loc_41 ;
          Goto "#4"
        else
        locinfo: loc_5 ;
          Goto "#5"
      ]> (
      <[ "#3" :=
        locinfo: loc_5 ;
        LocInfoE loc_31 ((LocInfoE loc_32 (!{PtrOp} (LocInfoE loc_33 ("buf")))) at{struct__xmlBuf} "use") <-{ IntOp size_t }
          LocInfoE loc_34 ((LocInfoE loc_35 (use{IntOp size_t} (LocInfoE loc_36 ((LocInfoE loc_37 (!{PtrOp} (LocInfoE loc_38 ("buf")))) at{struct__xmlBuf} "use")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_39 (use{IntOp size_t} (LocInfoE loc_40 ("len"))))) ;
        locinfo: loc_6 ;
        LocInfoE loc_21 ((LocInfoE loc_22 (!{PtrOp} (LocInfoE loc_23 ("buf")))) at{struct__xmlBuf} "content") <-{ PtrOp }
          LocInfoE loc_24 ((LocInfoE loc_25 (use{PtrOp} (LocInfoE loc_26 ((LocInfoE loc_27 (!{PtrOp} (LocInfoE loc_28 ("buf")))) at{struct__xmlBuf} "content")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_29 (use{IntOp size_t} (LocInfoE loc_30 ("len"))))) ;
        locinfo: loc_7 ;
        LocInfoE loc_11 ((LocInfoE loc_12 (!{PtrOp} (LocInfoE loc_13 ("buf")))) at{struct__xmlBuf} "size") <-{ IntOp size_t }
          LocInfoE loc_14 ((LocInfoE loc_15 (use{IntOp size_t} (LocInfoE loc_16 ((LocInfoE loc_17 (!{PtrOp} (LocInfoE loc_18 ("buf")))) at{struct__xmlBuf} "size")))) -{IntOp size_t, IntOp size_t} (LocInfoE loc_19 (use{IntOp size_t} (LocInfoE loc_20 ("len"))))) ;
        locinfo: loc_8 ;
        Return (LocInfoE loc_9 (use{IntOp size_t} (LocInfoE loc_10 ("len"))))
      ]> (
      <[ "#4" :=
        locinfo: loc_41 ;
        Return (LocInfoE loc_42 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_42 (i2v 0 i32))))
      ]> (
      <[ "#5" :=
        locinfo: loc_5 ;
        Goto "#3"
      ]> (
      <[ "#6" :=
        locinfo: loc_51 ;
        Return (LocInfoE loc_52 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_52 (i2v 0 i32))))
      ]> (
      <[ "#7" :=
        locinfo: loc_44 ;
        Goto "#2"
      ]> (
      <[ "#8" :=
        locinfo: loc_58 ;
        Return (LocInfoE loc_59 (UnOp (CastOp <| IntOp size_t) (IntOp i32) (LocInfoE loc_59 (i2v 0 i32))))
      ]> (
      <[ "#9" :=
        locinfo: loc_54 ;
        Goto "#1"
      ]> ∅)))))))))
    )
  }
end code
end RefinedCExamples.libxml2.surface.buffer_core.generated_code
