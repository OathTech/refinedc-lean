From refinedc.typing Require Import typing.
From refinedc.examples.tests Require Import generated_code.
From refinedc.examples.tests Require Import generated_spec.
From caesium Require Import builtins_specs.
Set Default Proof Using "Type".

(* Generated from [examples/tests.c]. *)
Section proof_context_noop.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [context_noop]. *)
  Lemma type_context_noop  (A : Type)  :
    ⊢ typed_function impl_context_noop (type_of_context_noop A).
  Proof.
    Local Open Scope printing_sugar.
    start_function "context_noop" ([[ty a] l]) => arg_a.
    prepare_parameters (ty a l).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "context_noop" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: print_sidecondition_goal "context_noop".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "context_noop".
  Qed.
End proof_context_noop.
