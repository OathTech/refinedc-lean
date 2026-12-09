# RefinedC frontend: a null pointer constant spelled as an integer is not converted to the pointer type at a return, an assignment or a call argument

Against RefinedC at 2e89846b (`frontend/ail_to_coq.ml`). Found while relating RefinedC's generated Caesium code to
Cerberus's Core semantics for the same C; reproduced with RefinedC's own built frontend.

## Input

```c
#define NULL 0
struct node { int value; struct node *next; unsigned char *data; };
struct node *clear(struct node *p) { return NULL; }
```

`refinedc check` on this file, in a project made by `refinedc init` (adding `no_build = true` to its
`rc-project.toml` skips the Coq build, which is not needed to see the generated code).

## What the frontend emits

In `proofs/input/generated_code.v`, the body of `impl_clear` ends in

```
Return (LocInfoE loc_3 (i2v 0 i32))
```

a four-byte `i32` integer returned from a function whose return type is `struct node *`.

## What C requires

C11 6.8.6.4¶3: the value of the return expression "is converted as if by assignment to the return type of the
function"; 6.3.2.3¶3: an integer constant expression with value 0 is a null pointer constant, and converted to a
pointer type it becomes a null pointer. The same conversion is required at simple assignment (6.5.16.1¶2) and at a
function call for each argument (6.5.2.2¶7). So `return 0;` here must yield the null pointer of type `struct node *`.

The explicit form `return (struct node *)0;` is already lowered correctly, to
`UnOp (CastOp PtrOp) (IntOp i32) (i2v 0 i32)`, which Caesium's `CastOpIP` evaluates to `NULL_loc` and the typing
rule `type_cast_zero_ptr` types as `null`; and `return ((void*)0);` to `NULL`. Only the implicit conversion is missing.

## Cause

`translate_expr` takes an optional goal type and, when it differs from the expression's own op-type, wraps the
expression in a cast (`ail_to_coq.ml:724–729`). The return arm computes the goal type only for an integer or boolean
return type:

```ocaml
(* ail_to_coq.ml:1086–1095 *)
| AilSreturn(e)       ->
    let blocks = snd (trans extra_attrs swstk ks stmts blocks) in
    let goal_ty =
      match ret_ty with
      | Some(OpInt(_)) -> ret_ty
      | Some(OpBool)   -> ret_ty
      | _              -> None
    in
    let e = translate_expr false goal_ty e in
    (locate (Return(e)), blocks)
```

The assignment arm (`:1126–1131`) and both call-argument arms (`:757–758`, `:881–882`) restrict the goal type the
same way, so `p = 0;` with `p` a pointer and `f(0)` with a pointer parameter lower a four-byte integer into a
pointer-sized slot as well (Caesium then gets stuck at the assignment's or the call's size check). The initialiser
arm (`:1421`) and the conditional-expression arm (`:575–576`) pass the full op-type and convert correctly.

## Consequences

For verification in RefinedC itself the gap fails closed: no typing rule puts an integer into a pointer slot without a
cast, so a function with this shape cannot be verified against a pointer-typed spec (the error is an unhelpful typing
failure rather than a translation error). For anyone relating the generated Caesium program to the C semantics it is
a wrong program: Core returns a null pointer, Caesium an integer, and no value relation can equate them.

## Suggested fix

Supply the pointer goal type at the four arms when the expression is integer-typed, so that the existing conversion
emits the same cast the explicit form gets:

```ocaml
let goal_ty =
  match ret_ty, op_type_tc_opt (loc_of e) (tc_of e) with
  | Some(OpInt(_)), _ | Some(OpBool), _ -> ret_ty
  | Some(OpPtr(_)), Some(OpInt(_))      -> ret_ty   (* a null pointer constant spelled as an integer *)
  | _                                   -> None
in
```

and likewise in the assignment and call-argument arms. Passing the full op-type as the initialiser arm does would
also be correct, but it additionally wraps every `return NULL;` (typed `void *`) in a pointer-to-pointer cast — the
identity in Caesium — which changes the generated code of many existing sources; the restricted form changes only
the erroneous ones. We have applied the restricted form in our port under a recorded policy and would retire it on
an upstream fix.
