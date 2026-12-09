From refinedc.typing Require Import typing.
From refinedc.examples.tests Require Import generated_code.
From refinedc.examples.tests Require Import generated_spec.
From caesium Require Import builtins_specs.
Set Default Proof Using "Type".

(* Generated from [examples/tests.c]. *)
Section proof_context_caller.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [context_caller]. *)
  Lemma type_context_caller (global_context_noop : loc)  :
    global_context_noop ◁ᵥ global_context_noop @ function_ptr (type_of_context_noop Z) -∗
    typed_function (impl_context_caller global_context_noop) (type_of_context_caller ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "context_caller" ([]) => local_n.
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      IPROP_HINT (ASSERT_COND "0") (λ _ : (),
        
        (set_lvar "tyl" (fun z => z @ (int i32)))
        )%I ::
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "context_caller" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: print_sidecondition_goal "context_caller".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "context_caller".
  Qed.
End proof_context_caller.
