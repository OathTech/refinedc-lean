# Example RefinedC project

This project exercises the translator with RefinedC's README example, linked-list
tutorial, paper allocator, spinlock and pointer examples. Their C bodies and
ported side files retain their source provenance.

It is an ordinary Lake package and library `ExampleProject` with the generated
modules under `ExampleProject/`, including one proof module that is expected to
be stuck. Because of it, [ExampleProject.lean](ExampleProject.lean) lists the
modules that build, where a project would usually build every module
(`globs = ["ExampleProject.*"]`). Its one requirement is the translator's
package from the surrounding checkout (`path = "../../frontend"`), which
brings the library. `rc-project.toml` holds the two settings the sources
need: the include directory and one heartbeat budget.

Side files (hand-written Lean that a source imports with `rc::import`) live in
the generated directory of their C source: `spinlock_def.lean` and
`spinlock_proof.lean` are in `ExampleProject/src/spinlock/`.

The project is in the default mode (no `--compat`),
so its generated modules import `RefinedC` and the extensions of
`RefinedC.LeanSupport` are on without a source naming them.

`src/alignment_sar.c` is this project's own example of the arithmetic right
shift of a negative signed value. Upstream's typing rule for `>>` requires a
nonnegative left operand; the rule for the negative case is the extension
`RefinedC.LeanSupport.ArithShift`. In a compat project the proof would stop
at upstream's `0 ≤ x`. `ExampleProject/src/alignment_sar/shift_examples.lean`
holds a few computed values of the shift; the proof does not use it.

`src/provider_context.c` calls through a C declaration that uses the libxml2
buffer ownership model from `RefinedCExamples/libxml2/surface/`. Its second
function checks that an unrelated theorem has no allocator premise.
`src/provider_code_import.c` uses the same model through a code-only import.

## Running

With the [requirements](../../docs/SETUP.md#requirements) installed and the opam
switch current, run from this directory:

```bash
lake exe cache get                          # Mathlib's compiled cache
lake exe refinedc-frontend src/example.c    # translate one C file
lake build                                  # check the proofs ExampleProject.lean imports
lake build ExampleProject.src.array_compare_without_owner.generated_proof_without_owner   # the expected stop: a Lean error
```

The generated modules are committed, so `lake build` works before any
translation, and after one `git status` shows whether the translator still
prints them. `check.sh` is the repository's own check of this directory: all
12 sources translate to the committed modules, the default target builds, and
the proof with the expected stop does not.

## Expected coverage

`lake build` builds the proofs of **40 functions**, and one proof stops,
across the 12 C inputs. The six upstream-derived inputs account for
33 built proofs; upstream's client function `test` of `t03_list.c` is left
out of this copy. The six project-owned inputs account for
seven built proofs and the missing-ownership stop. The table below
breaks down the upstream-derived group.

| Source | Functions | Without per-function additions | With additions | Not closed |
|---|---:|---:|---:|---:|
| `example.c` | 2 | 2 | 0 | 0 |
| `spinlock.c` | 5 | 5 | 0 | 0 |
| `paper_example_2_1.c` | 6 | 6 | 0 | 0 |
| `ordered_free.c` | 1 | 1 | 0 | 0 |
| `t03_list.c` | 11 | 11 | 0 | 0 |
| `pointers.c` | 8 | 8 | 0 | 0 |

Here “without per-function additions” counts the port of the upstream proof and
the proof routes qualified below. `sl_init` uses the port of upstream's own manual proof in
`ExampleProject/src/spinlock/spinlock_proof.lean`, which states the theorem in its own namespace. Membership uses Lean annotation compositions. The two
list reversals use the `List.reverse_cons` registration in
`RefinedC.LeanSupport.List`, an extension that is on in the default mode;
in a compat project without the line
`//@rc::import List from RefinedC.LeanSupport (for proofs only)`, `reverse`
and `rev_append` stop at a side condition and the other proofs of the file
build. There are no reversal side-file additions; this does not claim
identical upstream automation. The owned `alignment_sar.c` contributes one built proof in the
project-owned group.

`ordered_free.c` ports upstream `paper_example_2_2.c` under a different source
name and module namespace. It explicitly imports `RefinedC.Lithium.Multiset`;
`{n} + s` adds one occurrence, preserving duplicates. Its short `rc::tactics`
annotation uses Mathlib lemmas and ordinary Lean tactics through the existing
proof hook. Its proof needs more than the default heartbeat budget; the measured
per-function budget and its reason are in `rc-project.toml`.

`src/array_pointer_compare.c` verifies `!=` for uninitialized bytes and `==` for
an arbitrary list of initialized integers, preserving the complete array in
both cases. The rule is the extension `RefinedC.LeanSupport.PointerComparison`.
`src/buffer_pointer_compare.c` uses the same rule with the libxml2
`byteCells` representation for both ownership modes and returns the original
initialized/unknown byte list. Its pure tactic unfolds the length of the
byte model to discharge the nonempty-array obligation.
Run `lake exe refinedc-frontend` on either source to regenerate the proof modules.

## Expected stop

`src/array_compare_without_owner.c` removes the backing array from the byte
example. The pointer bounds still hold, and checking stops at
`alloc_alive_loc base` at the comparison.

The failing proof input remains generated and tracked. `ExampleProject.lean`
does not import it: it imports the proofs that build.
