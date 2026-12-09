# Writing Lean against the library

The usual way in is a C file: the frontend prints its code, specifications
and proof scripts as Lean modules ([SETUP.md](SETUP.md) describes that
workflow). This page is for writing those things by hand in Lean: a type of
your own, a typing rule for it, a function, its specification and its proof.

Everything here is in one file,
[RefinedCTest/Guide/HandWritten.lean](../RefinedCTest/Guide/HandWritten.lean).
It is a test module, so `lake build` elaborates it and `lake check` replays
it. The page says nothing that the file, or a variant of it named below, does
not show.

## Imports and namespaces

```lean
import RefinedC

open RefinedC.Caesium RefinedC.Iris RefinedC.Lithium RefinedC.Typing Iris Iris.BI Iris.ProofMode
```

`import RefinedC` brings in the type system, the proof search, the tactics
and this port's extensions ([below](#extensions)). `import RefinedC.Compat`
is the same without the extensions: the port of upstream RefinedC alone,
which a project with `compat = true` imports. The library's notations and tactic words are scoped, so nothing
works until the namespaces are open.

The first, second and fourth namespaces are needed together. The code is
`RefinedC.Caesium`'s. The type record `RefinedType`, the refinement types
`RType` with `x @@ r`, the integer type `int`, the class `TypeG`, the
judgements `typed_value`, `typed_val_expr` and `typed_stmt`, and the
notations `v ◁ᵥ ty` and `l ◁ₗ ty` are declared in `RefinedC.Iris`, not in
`RefinedC.Typing`. The other types (`constrained`, `&own`, `struct`,
`optional`, …), `typed_function` and the rules are `RefinedC.Typing`'s.
`RefinedC.Lithium` has `subsume`, the rule classes and tactic words such as
`liRepeat`. `Iris`, `Iris.BI` and `Iris.ProofMode` are iris-lean's.

Every declaration is stated for a resource collection `GF` with the type
system's ghost state:

```lean
variable {GF : BundledGFunctors} [TypeG GF]
```

Generated modules also declare `[GlobalG GF]`, which a specification needs
only when it mentions a global variable. Declaring it without using it gives
an unused-variable warning.

## A type

```lean
def pos_int (it : int_type) : RType GF Int := ⟨fun n => constrained (n @@ int it) iprop(⌜0 < n⌝)⟩
```

A refinement type is a family of types indexed by a mathematical value.
`n @@ pos_int i32` is an `int` holding `n`, with the fact `0 < n` attached by
`constrained`. `tyexists` and its notation `∃ₜ x, ty x` build a type that
hides a value in the same way.

## A rule and its registration

The type system has no rule that produces a `pos_int`, so one is needed to
return an `int` where a `pos_int` is expected:

```lean
theorem subsume_int_pos {A : Type} (M : LiModal GF) (v : val) (n : Int) (m : A → Int) (it : int_type)
    (T : A → IProp GF) :
    iprop(∃ x, ⌜n = m x⌝ ∗ ⌜0 < n⌝ ∗ T x) ⊢
    subsume (v ◁ᵥ n @@ int it) M (fun x => v ◁ᵥ (m x) @@ pos_int it) T := by
  …

@[reducible] def subsume_int_pos_inst := [instance subsume_int_pos]
attribute [instance 1001 - 0, li_instance] subsume_int_pos_inst
```

A rule is an entailment: the conclusion is a judgement, here `subsume`, the
premise is what remains to be proved, and `T` is the continuation. The
statement is modelled on `subsume_int_boolean_val` in
`RefinedC/Typing/IntExtras.lean`, and the proof is a few lines of iris-lean's
proof mode.

The last two lines register it. `[instance thm]` turns the entailment into an
instance of the rule's class. The attribute line makes it a Lean instance
with priority `1001 - cost`, where the cost is upstream's hint cost (0 for
most rules), and marks it with `li_instance` so that the proof search matches
it as upstream matches a rule.

Both attributes are needed. `li_instance` alone is an error. `instance`
alone is accepted, and the rule then never fires in the proof below: the
proof stops with the message shown under "A missing rule", as if the rule
did not exist. Nothing warns about it.

## A function

```lean
def impl_id_pos : function := {
  f_args := [("a", it_layout i32)],
  f_local_vars := [],
  f_init := "#0",
  f_code := (
    <[ "#0" :=
      Return (use{IntOp i32} ("a"))
    ]> ∅
  )
}
```

This is `int id_pos(int a) { return a; }` as the frontend prints a function,
without the location information (`LocInfoE loc_N (…)`) that a generated
module carries for its messages. A function is its argument and local slots
with their layouts and its basic blocks by label.
`RefinedCExamples/tutorial/t01_basic/generated_code.lean` has more.

## A specification

```lean
def type_of_id_pos : Int → FnParams GF :=
  fn(∀ n : Int; (n @@ (int (i32))); ⌜0 < n⌝)
    → ∃ () : Unit, (n @@ (pos_int (i32))); True
```

Reading left to right: the parameters (`rc::parameters`), the argument types
(`rc::args`), the precondition (`rc::requires`), the existentially quantified
results (`rc::exists`), the return type (`rc::returns`) and the postcondition
(`rc::ensures`).

## A proof

```lean
theorem type_id_pos :
    ⊢ typed_function (GF := GF) impl_id_pos type_of_id_pos := by
  start_function "id_pos" (n) => arg_a
  split_blocks ((
    ∅
  ) : gmap label (IProp GF)) (
    ([] : List Prop)
  )
  · liRepeat liRStep
```

`start_function` introduces the parameters (the pattern `(n)`) and the
locations of the arguments (the names after `=>`). `split_blocks` takes the
loop invariants and their pure parts, here none, and leaves one goal per
block. `liRepeat liRStep` runs the automation on a block. Here it finishes
the proof: returning uses `subsume_int_pos`, and the rule's side condition
`0 < n` is closed from the precondition on the way.

A generated proof module runs a fixed script after `split_blocks`, the
library's tactic `generated_proof_script`, which the file runs on the same
theorem:

```lean
  generated_proof_script "id_pos" ["#0"]
```

It takes the function's name and the labels of its blocks. On each block it
runs the automation, and reports a block the automation could not finish
("Type system got stuck in function … in block …"). It then runs the pure
solver on the side conditions that the rules left and reports one that
stays open ("Cannot solve side condition in function …"), and last deals
with what is still shelved.

A function's `rc::tactics` and `rc::lemmas` items are hints for the side
conditions the solver leaves. The tactic takes them as a list, as `simp`
takes lemmas, and runs each in turn on the goals that are left:

```lean
  generated_proof_script "min_array" ["#0", "#2"] [
    index_of_min_list_Z_take_1,
    index_of_min_list_Z_take_last,
    index_of_min_list_Z_take_not_last,
    (liAllGoals (liTry ((have : i = n := by liOmega); solve_goal))),
  ]
```

(from `RefinedCExamples/tutorial/t07_arrays`: three `rc::lemmas` items by
name, then an `rc::tactics` item in parentheses).

**What an `rc::lemmas` item must look like.** The item `l` is tried on every
side condition that is left, as `apply l` followed by the pure solver on the
lemma's hypotheses (`liAllGoals (liTry (liApply l; solve_goal; liAllGoals done))`,
upstream's `all: try by apply: l; solve_goal.`). It is not a rewrite rule, and
`simp` is not involved. So:

- **The lemma's conclusion must be the stuck goal**, as the message prints it
  under the line of dashes, up to the lemma's variables. An equation is
  matched in the direction it is printed: for a `return` the goal is
  `<value returned> = <value promised>`. A lemma that states it the other
  way round is not used.
- **The lemma's hypotheses are proved by the solver** from the hypotheses
  the message prints above the dashes (the preconditions and the branch
  conditions). They need not be there word for word; the solver that closes
  side conditions must be able to derive them.
- **A lemma that does not apply, or whose hypotheses the solver cannot
  prove, does nothing on that goal**, and nothing says so: the proof stops
  at the same goal as without the item.

The worked case is a clamp whose contract returns `{clamp100 x}`, with
`def clamp100 (x : Int) : Int := max 0 (min 100 x)` in a side file. The
automation does not unfold `clamp100`, so each `return` stops at a goal such
as

```text
H_4 : x < 0
---------------------------------------
0 = clamp100 x
```

Three lemmas, one per `return`, named in
`[[rc::lemmas("clamp100_below", "clamp100_above", "clamp100_inside")]]`,
close them:

```lean
theorem clamp100_below (x : Int) (h : x < 0) : 0 = clamp100 x := by unfold clamp100; omega
theorem clamp100_above (x : Int) (h : 100 < x) : 100 = clamp100 x := by unfold clamp100; omega
theorem clamp100_inside (x : Int) (h1 : 0 ≤ x) (h2 : x ≤ 100) : x = clamp100 x := by unfold clamp100; omega
```

That case and three variants of it were built on 2026-12-03 in a scratch
project made as the setup guide says; they are not in the file above. With
the lemmas as shown the proof builds, with no unused-hint warning. With the conclusions
turned round (`clamp100 x = 0`) the proof stops at `0 = clamp100 x`, as if
no lemma were named. With the hypotheses in forms the context does not hold
(`x + 1 ≤ 0`, `2 * x > 200`, `-1 < x` and `x < 101`) the proof builds. With a
hypothesis that does not follow (`x < -5`) it stops at `0 = clamp100 x`
again. The tree tutorial's `leftmost_branch` has the same shape with a
relation in place of an equation: its conclusion is the stuck goal and its
hypothesis is in the context.

A hint that changes no goal in a proof that goes through is reported as
unused (`linter.refinedc.unusedHint`), as `simp` reports an unused
argument; the remedy is to remove the item from the C source. The file has
an example.

A hint that never has an effect, or a branch of a hint that never runs in
the proof ("this tactic is never executed"), is a build warning, and
warnings fail the build; the remedy is to remove it from the annotation. A
source shared between a default-mode project and a `--compat` project needs
hints that run in both. A hand-written proof writes only the steps it needs.

## Messages

The reports below come from the `print_*_goal` stages of the generated
script: a headline, the hypotheses, a line of dashes, the goal. They are
upstream's; the last sentence is this port's. The theorem is not proved:
upstream would admit the goal and fail at `Qed`. A script without those
stages, such as `type_id_pos`'s, ends with Lean's own "unsolved goals" and
the same goal in iris-lean's display.

**A missing precondition.** Without `⌜0 < n⌝` in the specification, the
rule's side condition has nothing to follow from. The file checks this
message of the generated script with `#guard_msgs`:

```text
error: Cannot solve side condition in function "id_pos" !
Goal:
n : Int
---------------------------------------
0 < n


The automation could not close the goal above, so this theorem is not proved. (Upstream RefinedC admits such a goal, continues and fails at `Qed`; this port stops here.)
```

**A missing rule.** Without the registration of `subsume_int_pos`, or with
`instance` and no `li_instance`, the block stops at the judgement that no
rule applies to:

```text
error: Type system got stuck in function "id_pos" in block "#0" !
Goal:
n : Int
arg_a : loc
H : 0 < n
…
---------------------------------------

∗✝ : v_1 ◁ᵥ n @@ int i32
⊢
li.modal (lm_fupd CoPset.full)
  (li.bind1 (li.subsume (id (v ◁ᵥ n @@ int i32)) (lm_fupd CoPset.full) fun x => v ◁ᵥ n @@ pos_int i32) fun x =>
    li.bind0 (li.exhale iprop(True)) li.done)
```

The head of the goal names what is missing: a `subsume` from `int` to
`pos_int`.

**A bound the solver does not evaluate.** Over `import RefinedC.Compat` the
arithmetic solver reads `max_int i32`, `min_int i32` and closed powers as
opaque terms, so a side condition such as `n + 1 ≤ max_int i32` under
`n < 2147483647` stays open. The message then ends with a sentence naming
the extension that turns them into numerals
(`RefinedCTest/Regressions/CompatExtensionsOff.lean` checks it). Over
`import RefinedC` the extension is loaded and the side condition closes.

## Names that exist in more than one layer

With several layers open, these names are ambiguous and need their
namespace:

| Name | Declared in |
| --- | --- |
| `heap_alloc` | `RefinedC.Caesium` (the function on heaps), `RefinedC.Iris` (the lemma about it) |
| `int_readout` | `RefinedC.Iris`, `RefinedC.Adequacy` |
| `Return` | `RefinedC.Caesium` (the statement), `RefinedC.Adequacy` (an activation's return) |
| `liRewriteUsing` | `RefinedC.Lithium`, `RefinedC.Tactics` |
| `fill` | `RefinedC.Caesium`, iris-lean's `Iris.ProgramLogic` |

The file above does not open `RefinedC.Tactics`, `RefinedC.Adequacy` or
`Iris.ProgramLogic`. Generated modules open `RefinedC.Tactics`; a proof
needs it only to name the tactic counterparts' own functions.

## Extensions

Six modules under `RefinedC/LeanSupport` add proof support that upstream
does not have: `RefinedC.LeanSupport.GroundBounds` (integer bounds and closed
powers become numerals before the arithmetic solver),
`RefinedC.LeanSupport.List` (a rewrite for list reversal),
`RefinedC.LeanSupport.PointerComparison` (rules for comparing array
pointers), `RefinedC.LeanSupport.BytewiseAlive` (owned bytes witness that
their allocation is alive), `RefinedC.LeanSupport.BoolArith` (rules for unary `-` and `~` on a
boolean) and `RefinedC.LeanSupport.ArithShift` (the rule for `>>` on a
negative operand). `import RefinedC` brings in all six, so a hand-written
file that imports the root has them. A file that wants the port of upstream
alone imports `RefinedC.Compat`, and then any of the six by its module
name; a C file of a compat project asks for one with
`//@rc::import … (for proofs only)`. A module takes effect in every module
that imports it, directly or through another import. The multiset library,
`RefinedC.Lithium.Multiset`, is in neither root.
[RefinedC/LeanSupport](../RefinedC/LeanSupport/README.md) says more.

## Adequacy

`type_id_pos` is a statement in separation logic.
`RefinedC.Adequacy.function_adequacy` turns such a theorem into a statement
about executions of the Caesium step relation. It needs a physical state that
realises the precondition, which is most of the work:
[RefinedCTest/Adequacy/Function.lean](../RefinedCTest/Adequacy/Function.lean)
does it for the tutorial's `add1`, and
[RefinedC/Adequacy](../RefinedC/Adequacy/README.md) says what the theorem
states.
