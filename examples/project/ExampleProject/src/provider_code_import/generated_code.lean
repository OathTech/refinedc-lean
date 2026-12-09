import RefinedC.Caesium.notation
import RefinedC.Typing.Annotations
import RefinedCExamples.libxml2.surface.buffer_core.buffer_model
open RefinedC.Caesium RefinedC.Typing
open RefinedC.Typing.to_uninit_annot RefinedC.Typing.stop_annot RefinedC.Typing.share_annot RefinedC.Typing.unfold_once_annot RefinedC.Typing.learn_annot RefinedC.Typing.learn_alignment_annot RefinedC.Typing.LockAnnot RefinedC.Typing.reduce_annot RefinedC.Typing.assert_annot

open RefinedCExamples.libxml2.surface.buffer_core.buffer_model
namespace ExampleProject.src.provider_code_import.generated_code
/- Generated from [src/provider_code_import.c]. -/
section code

  /- Definition of function [keep_buffer]. -/
  def impl_keep_buffer : function := {
    f_args := [
      ("p", void*)
    ],
    f_local_vars := [
    ],
    f_init := "#0",
    f_code := (
      <[ "#0" :=
        Return (VOID)
      ]> ∅
    )
  }
end code
end ExampleProject.src.provider_code_import.generated_code
