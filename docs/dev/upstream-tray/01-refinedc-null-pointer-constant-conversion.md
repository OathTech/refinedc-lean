# RefinedC frontend: `0` used as a null pointer is not converted to the pointer type at a return, an assignment or a call argument

For `return 0;` in a function that returns a pointer (and likewise `p = 0;` and `f(0)` for a pointer `p` or
parameter), the frontend emits the `i32` integer `i2v 0 i32` with no cast. C requires the null pointer constant to be
converted to the pointer type there, and the frontend does emit that conversion for `return (T *)0;` and for an
initialiser `T *p = 0;`.

Observed on RefinedC `2e89846b` (`frontend/ail_to_coq.ml`). A draft report, not yet submitted.

## Reproduction

```c
#define NULL 0
struct node { int value; struct node *next; unsigned char *data; };
struct node *clear(struct node *p) { return NULL; }
```

Save this as `input.c` in an empty directory and run `refinedc init`, then `refinedc check --no-build input.c`
(`--no-build` skips the Coq build, which is not needed to see the generated code). In
`proofs/input/generated_code.v` the body of `impl_clear` is

```
        locinfo: loc_2 ;
        Return (LocInfoE loc_3 (i2v 0 i32))
```

Variants of the function, same commands (location wrappers omitted except in the first line):

| Source | Generated |
|---|---|
| `return (struct node *)0;` | `Return (LocInfoE loc_3 (UnOp (CastOp $ PtrOp) (IntOp i32) (LocInfoE loc_4 (i2v 0 i32))))` |
| `return ((void*)0);` | `Return (NULL)` |
| `p = 0;` and `p->next = 0;` | `… <-{ PtrOp } (i2v 0 i32)` |
| `g(0)`, `g` a function or a function pointer with a pointer parameter | `Call … [@{expr} (i2v 0 i32) ]` |
| `struct node *p = 0;` | `"p" <-{ PtrOp } (UnOp (CastOp $ PtrOp) (IntOp i32) (i2v 0 i32))` |
| `return c ? 0 : p;` | the `0` branch is `UnOp (CastOp $ PtrOp) (IntOp i32) (i2v 0 i32)` |

## Expected

C11 6.8.6.4¶3: if the return expression's type differs from the function's return type, "the value is converted as if
by assignment to an object having the return type of the function". 6.3.2.3¶3: "An integer constant expression with
the value 0 […] is called a null pointer constant", and converting it to a pointer type gives a null pointer.
6.5.16.1¶2: in simple assignment "the value of the right operand is converted to the type of the assignment
expression". 6.5.2.2¶7: with a prototype, "the arguments are implicitly converted, as if by assignment, to the types
of the corresponding parameters". So all three should produce what the explicit cast and the initialiser already do:
`UnOp (CastOp $ PtrOp) (IntOp i32) (i2v 0 i32)`, which `CastOpIP` (`theories/caesium/lang.v:365`) evaluates to
`NULL_loc` and `type_cast_zero_ptr` (`theories/typing/own.v:567`) types as `null`.

## Cause

`translate_expr` takes an optional goal type and wraps its result in a cast when the goal differs from the
expression's own op-type (`ail_to_coq.ml:724–729`). The return arm passes a goal only for an integer or boolean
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

The assignment arm (`:1126–1131`) and the two call-argument arms (`:757–758` for a named function, `:881–882` for
any other callee) restrict the goal in the same way. The initialiser arm (`:1421`) and the conditional-expression arm
(`:575–576`) pass the full op-type, which is why they convert.

## Consequences

With a pointer-typed specification the verification fails, so nothing false is proved. For example

```c
[[rc::returns("null")]]
void *get_null(void) { return 0; }
```

stops with `Type system got stuck in function "get_null"` at the goal `i2v 0 i32 ∶ 0 @ int<i32>` against
`i2v 0 i32 ∶ null`, and the proof is not accepted (`Attempt to save an incomplete proof`). The same happens for
`*p = 0;` with `ensures("own p : null")` and for `take(0)` where `take` has `args("null")`; each is accepted when the
`0` is written `(void *)0`. The message does not point at the missing conversion. The same `get_null` annotated
`[[rc::returns("{0} @ int<i32>")]]` is accepted: the generated function does return a four-byte integer. Reading
`AssignS` and `CallS` in `lang.v`, the assignment and call forms have no step in Caesium, since both require the
value to have the pointer's size; we did not run this.

## Suggested fix

Give the pointer goal type at the four arms when the expression has integer type, so that the existing conversion
emits the cast. Against `2e89846b`:

```diff
--- a/frontend/ail_to_coq.ml
+++ b/frontend/ail_to_coq.ml
@@ -330,4 +330,15 @@
   op_type_opt loc (c_type_of_type_cat tc)
 
+(* Goal type for an expression converted as if by assignment (return value,
+   assigned value, argument). A pointer slot only gets one for an expression
+   of integer type, i.e., a null pointer constant such as [0]. *)
+let conv_goal_ty : Coq_ast.op_type option -> ail_expr
+    -> Coq_ast.op_type option = fun slot_ty e ->
+  match (slot_ty, op_type_tc_opt (loc_of e) (tc_of e)) with
+  | (Some(OpInt(_)), _             ) -> slot_ty
+  | (Some(OpBool)  , _             ) -> slot_ty
+  | (Some(OpPtr(_)), Some(OpInt(_))) -> slot_ty
+  | (_             , _             ) -> None
+
 let rec align_of : c_type -> int = fun c_ty ->
   let Ctype.(Ctype(annots, c_ty)) = c_ty in
@@ -754,8 +765,6 @@
         let fn i e =
           let (_, ty, _) = List.nth args i in
-          match op_type_opt Cerb_location.unknown ty with
-          | Some(OpInt(_)) as goal_ty -> translate_expr false goal_ty e
-          | Some(OpBool)   as goal_ty -> translate_expr false goal_ty e
-          | _                         -> translate_expr false None e
+          let slot_ty = op_type_opt Cerb_location.unknown ty in
+          translate_expr false (conv_goal_ty slot_ty e) e
         in
         List.mapi fn es
@@ -878,8 +887,6 @@
         let fn i e =
           let ty = List.nth arg_tys i in
-          match op_type_opt Cerb_location.unknown ty with
-          | Some(OpInt(_)) as goal_ty -> translate_expr false goal_ty e
-          | Some(OpBool)   as goal_ty -> translate_expr false goal_ty e
-          | _                         -> translate_expr false None e
+          let slot_ty = op_type_opt Cerb_location.unknown ty in
+          translate_expr false (conv_goal_ty slot_ty e) e
         in
         List.mapi fn es
@@ -1086,11 +1093,5 @@
       | AilSreturn(e)       ->
           let blocks = snd (trans extra_attrs swstk ks stmts blocks) in
-          let goal_ty =
-            match ret_ty with
-            | Some(OpInt(_)) -> ret_ty
-            | Some(OpBool)   -> ret_ty
-            | _              -> None
-          in
-          let e = translate_expr false goal_ty e in
+          let e = translate_expr false (conv_goal_ty ret_ty e) e in
           (locate (Return(e)), blocks)
       (* All the other constructors. *)
@@ -1125,9 +1126,5 @@
                 let ot = op_type_of_tc (loc_of e) (tc_of e) in
                 let goal_ty =
-                  let ty_opt = op_type_tc_opt (loc_of e) (tc_of e) in
-                  match ty_opt with
-                  | Some(OpInt(_)) -> ty_opt
-                  | Some(OpBool)   -> ty_opt
-                  | _              -> None
+                  conv_goal_ty (op_type_tc_opt (loc_of e) (tc_of e)) e2
                 in
                 let e2 = translate_expr false goal_ty e2 in
```

With this patch the reproducer and the assignment and call variants above emit
`UnOp (CastOp $ PtrOp) (IntOp i32) (i2v 0 i32)`, the three annotated examples are accepted, and the generated files
of the 57 example sources in the repository (the Makefile's `C_SRC`) are byte-identical to the unpatched frontend's.
Passing the slot's op-type unconditionally, as the initialiser arm does, also fixes the reproducer, but it wraps
pointer-typed expressions in a `CastOp PtrOp` from `PtrOp` as well and changes `generated_code.v` for 34 of the 57
sources; we did not check the proofs against that output.

## How this was checked

On 2026-12-10, x86-64 Linux, with RefinedC built from `2e89846b` in its own opam switch (Rocq 9.1.0, OCaml 4.14.2):

- The reproduction and every row of the table were run as written with the built frontend.
- Every quoted line and line number was compared with the source at `2e89846b`; the C11 text with N1570.
- The annotated examples were translated with `refinedc check --no-build`, and the generated files compiled with the
  switch's `coqc`, with the flags of the generated `dune` file, against the repository's built theories.
- The patch above was applied to a copy of `frontend/` and built with `dune`. The patched and unpatched frontends
  were each run over the 57 sources: 462 generated files (`generated_code.v`, `generated_spec.v`,
  `generated_proof_*.v`) compared, none different. The annotated examples were rechecked with `coqc` as above.
- Not checked: any commit after `2e89846b`, and the full Coq build of the examples with the patched frontend (their
  generated files are unchanged).

Prepared by the maintainers of [refinedc-lean](https://github.com/OathTech/refinedc-lean), an independent Lean 4 port
of RefinedC built with an AI system; this report was prepared with one and checked as described above. The port
applies the same restricted conversion (`nullConstGoal` in
[`frontend/RefinedCFrontend/AilToCoq.lean`](../../../frontend/RefinedCFrontend/AilToCoq.lean)).
