import RefinedC.Typing.Base
/- FOLLOWED: RefinedC 2e89846b, typing/annotations.v, complete payload types
and constructors. Coq Set becomes Lean Type; strings use the port counterpart. -/
namespace RefinedC.Typing
inductive to_uninit_annot where | ToUninit
inductive stop_annot where | StopAnnot
inductive share_annot where | ShareAnnot
inductive unfold_once_annot where | UnfoldOnceAnnot
inductive learn_annot where | LearnAnnot
inductive learn_alignment_annot where | LearnAlignmentAnnot
inductive LockAnnot where | UnlockA
inductive reduce_annot where | ReduceAnnot
inductive assert_annot where | AssertAnnot (s : String)
end RefinedC.Typing
