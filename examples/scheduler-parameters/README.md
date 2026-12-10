# Model parameters: three small examples

Can a generated RefinedC body use an abstract classifier, preserve its recursive
data structure and call another body specialized to the same classifier? This
example checks those three uses together. It contributes zero upstream scheduler
body proofs.

## The checked contract

[packet.c](src/packet.c) stores a classifier tag in a 32-bit field of each list
node. For a nonempty list, `packet_tag` reads the first field, returns its
mathematical value in eight bits and gives back ownership of the entire original
list. The head packet ID is a logical index, and the client supplies the classifier.
[packet_model.lean](proofs/src/packet/packet_model.lean) expresses the upstream law as a
one-field proposition, `ByteBound classify`. Its field is exactly
`∀ id, (classify id : Int) < max_int u8 + 1`. The side lemma converts that
inequality to the upper bound needed for the C cast.

| Elaborated declaration | What a client can rely on |
| --- | --- |
| `packet_list_rec`, `packet_list`, `packet_list_unfold` | The fixed point takes a list and a model. Unfolding a node uses that model for both its head tag and its tail. The four generated place/value simplification instances use the same unfold lemma. |
| `type_packet_tag model` | Proves the body for each explicit model, with no callee premise. |
| `type_call_packet_tag f model` | Requires the Iris function-pointer premise for `type_of_packet_tag model` at `f`. Its conclusion uses `type_of_call_packet_tag model`. |
| `type_narrow_tag classify _bound` | Accepts the classifier and its proof separately. The proof is an explicit argument of both the specification and theorem. Only the proof script uses the law to establish the result. |

[PacketClient.lean](proofs/PacketClient.lean) checks the exact return refinements 3
and 7 on the same packet, the retained list ownership, and specialization of
the generated theorems. It invokes the narrowing theorem with an arbitrary
universal bound by passing that proof to the constructor of `ByteBound`.
Its negative call changes only the model in the
function-pointer premise. The test keeps the Iris implementation of
`function_ptr` folded while Lean compares its contract arguments. A
definitionally equal alias for the callee's model succeeds in the same test. A separate theorem rules out any model returning
256 on even one packet.

## Run

This directory is an ordinary Lake package: `lakefile.toml` has one requirement, the translator's package of the
surrounding checkout, and one library, `proofs`, which builds every module under `proofs/`. With the
[requirements](../../docs/SETUP.md#requirements) installed and the opam switch current, from this directory:

```bash
lake exe cache get                         # Mathlib's compiled cache
lake exe refinedc-frontend src/packet.c    # writes proofs/src/packet/generated_*.lean
lake build
lake check --inadvisably-no-sandbox        # see docs/SETUP.md for what it needs and what can be claimed
```

The translator regenerates the code, specification and three body proofs.
`lake build` builds every module under `proofs/`, the hand-written model
(`proofs/src/packet/packet_model.lean`) and the client module
(`proofs/PacketClient.lean`) included, and `lake check --inadvisably-no-sandbox`
replays all of it through the kernel and checks the axioms. This package takes
the library from the surrounding checkout by path, so the sandboxed
`lake check` cannot find it
([setup guide](../../docs/SETUP.md#what-lake-check-says)), and nothing is
claimed from the run without the sandbox. To inspect the client assumptions and the
model arguments in your own build, run `lake env lean --stdin` with this input.

```lean
import proofs.PacketClient
open proofs.src.packet
#check @generated_spec.packet_list_unfold
#check @generated_proof_call_packet_tag.type_call_packet_tag
#check @generated_proof_narrow_tag.type_narrow_tag
#print axioms PacketClient.call_three
#print axioms PacketClient.call_seven
#print axioms PacketClient.rejects_256
```

## Reproduce the two failures

- Remove the caller's model mapping using
  `sed '/rc::instantiate/d' src/packet.c > src/missing.c`.
  `lake exe refinedc-frontend src/missing.c` refuses it (exit 1) with
  `Context instantiation unsuccessful for function [call_packet_tag]`.
- Run `lake exe refinedc-frontend src/bare_bound.c` and then `lake build`.
  [bare_bound.c](src/bare_bound.c) uses the same narrowing function with the
  law written as a universal hypothesis. Its specification builds and its body
  theorem retains the named binder. The body proof fails at default recursion
  depth in `liRStep`, before the annotated side proof runs. The record form in
  `packet.c` accepts the same law and proves the cast at the same limits. This is a
  proof-search limitation of the raw spelling; the fixture documents the
  observed phase without depending on a particular diagnostic line number.
  Remove `proofs/src/bare_bound/` afterwards: the package builds every module
  under `proofs/`.

The upstream scheduler itself is in `RefinedCExamples/examples/scheduler/`. Its 20 stored body proofs are
separate from these three parameter examples. The frontend refuses one of its sources for a folded `sizeof`,
so those proofs are checked but cannot be regenerated from C; the
[release punch list](../../docs/PUBLIC-ALPHA.md) tracks this.
