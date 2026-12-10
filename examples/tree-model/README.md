# An external recursive model

This example verifies three C functions over finite, owned binary trees:

| Function | Contract |
| --- | --- |
| `tree_empty` | Return the empty tree, represented by `NULL`. |
| `tree_root` | Read a nonempty tree's root key and preserve ownership. |
| `tree_first` | Follow left children, return the last key seen (or the fallback for an empty tree), and preserve ownership. |

The keys need not be ordered: `tree_first` is **not** a minimum query. The example
does not allocate nodes or assume an allocator implementation.

The C typedef relates nullable pointers to the recursive `Tree` model through
`view`. Four ordinary `SimplBoth` instances in `proofs/src/tree/tree_model.lean` recover the
empty/branch constructors from the pointer case split. The two lemmas named by
`rc::lemmas` discharge the inductive `Leftmost` postcondition. The side theorem
`leftmost_iff` proves that this relation specifies exactly `result = first
fallback tree`; it is not a weaker approximation of the query result.

These kernel-checked extension proofs live in the example's side module. The generated C proofs
use the existing public extension interfaces and unchanged automation. No
`rc::manual_proof`, generated-proof edits, engine changes, namespace exceptions,
new axioms or increased Lean limits are involved. This is a new example with
explicit model support, not an increase in automatic upstream example coverage.
The authored support is four constructor-view instances, two relation lemmas,
and three lemmas establishing the relation's exact functional meaning. The
constructor-view pattern follows the existing
[`t08_tree_extra.lean`](../../RefinedCExamples/tutorial/t08_tree/t08_tree_extra.lean)
interface; the small leftmost query and its specification are local to this
example.

## Run

This directory is an ordinary Lake package: `lakefile.toml` has one requirement, the translator's package of the
surrounding checkout, and one library, `proofs`, which builds every module under `proofs/`. With the
[requirements](../../docs/SETUP.md#requirements) installed and the opam switch current, from this directory:

```sh
lake exe cache get                       # Mathlib's compiled cache
lake exe refinedc-frontend src/tree.c    # writes proofs/src/tree/generated_*.lean
lake build
lake check --inadvisably-no-sandbox      # see docs/SETUP.md for what it needs and what can be claimed
```

The translator lists three theorems, and `lake build` proves them. `lake check --inadvisably-no-sandbox` then
replays them through the kernel and accepts only `propext`, `Classical.choice` and `Quot.sound`. This package takes
the library from the surrounding checkout by path, so the sandboxed `lake check` cannot find it
([setup guide](../../docs/SETUP.md#what-lake-check-says)), and nothing is claimed from the run without the sandbox.
The library is named `proofs` because
`tree.c` and `tree_model.lean` name the module root `proofs.src.tree`. To do the same in a package of your own,
make it with `lake new`, add the requirement and the `globs` line ([setup guide](../../docs/SETUP.md#your-own-project)),
and copy `src/tree.c` and `proofs/src/tree/tree_model.lean` to the same places.

The model file is a side file: it lives in `proofs/src/tree/`, beside the
generated modules. Its namespace matches the module path
in `//@rc::import tree_model from proofs.src.tree`. Change those paths together
when moving the example. Add model equations/lemmas in the side file and name
applicable lemmas in `rc::lemmas`; never edit the generated proof.

## Exercise the extension

These are optional experiments, not a repository release gate. Each is one edit of `src/tree.c`, made by hand in an
editor, followed by the same two commands:

```sh
lake exe refinedc-frontend src/tree.c
lake build
```

Undo each edit before the next. In this checkout `git checkout src/tree.c` does that; run the two commands once
more at the end, so that the generated modules are those of the original source again.

**A missing lemma.** Delete the line `[[rc::lemmas("leftmost_empty", "leftmost_branch")]]` above `tree_first`. The
translator still lists three theorems. `lake build` builds the proofs of `tree_empty` and `tree_root` and fails on
exactly one module, `proofs.src.tree.generated_proof_tree_first`, with a Lean error at a `Leftmost` side condition:

```
error: proofs/src/tree/generated_proof_tree_first.lean:23:91: Cannot solve side condition in function "tree_first" !
…
H_1 : Leftmost val_1 val x'
---------------------------------------
Leftmost fallback (val.branch val_1 val_2) x'
```

The model and all its proofs are still there: the automation does not use a lemma that the function does not name.
A parser error, a missing dependency or a timeout is a failed experiment, not the expected result.

**A wrong result.** With the `rc::lemmas` line back, change the postcondition `{Leftmost fallback tree result}` to
`{Leftmost fallback tree (result + 1)}`. That asks the returned value plus one to be the leftmost key; for an empty
tree with fallback zero it would require `Leftmost 0 empty 1`, though the C function returns zero. `lake build`
fails on the same module, and the reported obligation is `Leftmost fallback empty (fallback + 1)`.

While a proof module is stuck, `lake build` and `lake check` fail for the package, which builds every module under
`proofs/`.

**A change to the C.** With the original source back, introduce a local variable in the root query, leaving its
contract and the side proof unchanged. Replace

```c
int tree_root(tree_t *tree) { return (*tree)->key; }
```

by

```c
int tree_root(tree_t *tree) { int key = (*tree)->key; return key; }
```

The three proofs must still build, and regeneration leaves the side file `proofs/src/tree/tree_model.lean` alone:
in this checkout `git status` shows `src/tree.c` as the only modified file. Undo the edit as above.

## The model's axioms

To see the axioms of the model equivalence theorem on its own:

```sh
mkdir -p .tmp
cat > .tmp/ModelAxioms.lean <<'LEAN'
import proofs.src.tree.tree_model
#print axioms proofs.src.tree.tree_model.leftmost_iff
LEAN
lake env lean .tmp/ModelAxioms.lean
```

The package builds every module under `proofs/`, the model module included, so `lake check --inadvisably-no-sandbox` replays it with
the C theorems. The equivalence and the two relation lemmas use no axioms; the four simplification instances
use only `propext`.
