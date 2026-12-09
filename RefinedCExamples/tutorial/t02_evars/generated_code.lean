import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

namespace RefinedCExamples.tutorial.t02_evars.generated_code
/- Generated from [tutorial/t02_evars.c]. -/
section code
  def file_0 : String := "include/refinedc.h"
  def file_1 : String := "tutorial/t02_evars.c"
  def loc_2 : location_info := LocationInfo file_0 66 2 66 47
  def loc_3 : location_info := LocationInfo file_0 66 9 66 46
  def loc_4 : location_info := LocationInfo file_0 66 9 66 32
  def loc_5 : location_info := LocationInfo file_0 66 33 66 37
  def loc_6 : location_info := LocationInfo file_0 66 33 66 37
  def loc_7 : location_info := LocationInfo file_0 66 39 66 45
  def loc_8 : location_info := LocationInfo file_0 66 39 66 45
  def loc_11 : location_info := LocationInfo file_1 32 2 32 9
  def loc_15 : location_info := LocationInfo file_1 70 2 70 9
  def loc_19 : location_info := LocationInfo file_1 86 2 86 11
  def loc_20 : location_info := LocationInfo file_1 86 9 86 10
  def loc_23 : location_info := LocationInfo file_1 120 2 120 9
  def loc_27 : location_info := LocationInfo file_1 160 2 160 12
  def loc_28 : location_info := LocationInfo file_1 160 9 160 11
  def loc_31 : location_info := LocationInfo file_1 203 2 203 12
  def loc_32 : location_info := LocationInfo file_1 203 9 203 11

  /- Definition of struct [__cerbty_unnamed_tag_3]. -/
  -- upstream's name carries `__`; the style name check is off for this declaration only
  set_option linter.iris.style.nameCheck false in
  def struct___cerbty_unnamed_tag_3 : struct_layout := {
    sl_members := [
      (some "__dummy_max_align_t", void*)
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

  /- Definition of function [evar_create]. -/
  def impl_evar_create : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_11 ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [evar_create_sidecond]. -/
  def impl_evar_create_sidecond : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_15 ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [evar_create_return_int]. -/
  def impl_evar_create_return_int : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_19 ;
        Return (LocInfoE loc_20 (i2v 5 i32))
      ]> ∅
    )
  }

  /- Definition of function [evar_instantiate_wrong]. -/
  def impl_evar_instantiate_wrong : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_23 ;
        Return (VOID)
      ]> ∅
    )
  }

  /- Definition of function [return_multiple_of_8]. -/
  def impl_return_multiple_of_8 : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_27 ;
        Return (LocInfoE loc_28 (i2v 32 i32))
      ]> ∅
    )
  }

  /- Definition of function [return_multiple_of_5]. -/
  def impl_return_multiple_of_5 : function := {
    f_args := [
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        locinfo: loc_31 ;
        Return (LocInfoE loc_32 (i2v 20 i32))
      ]> ∅
    )
  }
end code
end RefinedCExamples.tutorial.t02_evars.generated_code
