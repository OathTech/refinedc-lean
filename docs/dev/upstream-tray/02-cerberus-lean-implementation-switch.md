# cerberus-lean: the implementation choice (`DefaultImpl` / `HafniumImpl`, the signedness of `char`) as a switch of the producer and the driver

**Provider update.** The original request below describes the provider before
D20. Cerberus D20 (landing record `9e6cf1b54`) supplies the profile
in process and on the driver command line. Its Cabs JSON is profile-independent.
The verifier on main pins a revision with D20 (`9e6cf1b54`) and selects the Hafnium profile. The [alpha punch list](../../PUBLIC-ALPHA.md#2-match-the-program-presented-to-the-verifier)
tracks integration and the end-to-end signedness witnesses.

Against cerberus-lean at 704c4e697 (the pin of cerberus-caesium; the same at the next candidate b4a48f635). Found while
validating cerberus-caesium's Ail→Caesium translation byte for byte against RefinedC's generated Coq: RefinedC's frontend
runs Cerberus under `HafniumImpl`, cerberus-lean's producer and Lean driver under `DefaultImpl`, and the two disagree on
every character constant the desugarer evaluates. First filed 2026-10-16 (cerberus-caesium's plan, filing 1: `char_is_signed`
as a parameter of the implementation); recorded in `lean_frontend/TODO.md` at 76f7c58a4 ("The implementation as a
parameter: `char` signedness first"). This note is the same ask in the form the consumer needs: a per-run switch on both
engines.

## Input

```c
int k(int c) { switch (c) { case '\377': return 1; case '\200': return 2; default: return 0; } }
int f(void) { int a['\377' > 0 ? 2 : 1]; a[0] = 0; return a[0]; }
```

## The two values

- Under `HafniumImpl` (`char` unsigned): the `case` labels are 255 and 128; `a` has 2 elements. RefinedC's frontend
  (`frontend/cerb_wrapper.ml:44`, `Ocaml_implementation.(set (HafniumImpl.impl))` before the C frontend runs) prints
  `<[ 255 := 0%nat ]> $ <[ 128 := 1%nat ]>` and `mk_array_layout (it_layout i32) 2`.
- Under `DefaultImpl` (`char` signed): −1 and −128; 1 element. cerberus-lean's producer (`main.exe --cabs-json`) and the
  Lean driver give these, and the translation over them prints `<[ -1 := 0%nat ]> $ <[ -128 := 1%nat ]>` and
  `mk_array_layout (it_layout i32) 1`.

Both are C (C11 6.2.5¶15 leaves the choice to the implementation; J.3.4). The point is that the choice is fixed at build
time in cerberus-lean, where RefinedC makes it programmatically in its own OCaml; a consumer that must reproduce
RefinedC's results through cerberus-lean's executables cannot select it.

## Where the choice lives

- The model: `frontend/model/implementation.lem:86–87` — `is_signed_ity_norm` is `(Ocaml_implementation.get()).is_signed_ity`
  on the OCaml target and `CerberusImpl.is_signed_ity` on the Lean target; `Implementation.is_signed_ity` (`:121–122`)
  resolves an enum and calls it.
- The OCaml side: `ocaml_frontend/ocaml_implementation.ml` — `DefaultImpl` (`:114–274`, `~char_is_signed:true` at `:257`),
  `HafniumImpl` (`:357–396`, `~char_is_signed:false` at `:378`, every other field `DefaultImpl`'s), the once-only
  `set`/`get` pair (`:426–438`, `DefaultImpl.impl` until `set` is called). The producer `backend/driver/main.ml:133–140`
  calls `set` only for the CHERI memory model (`MorelloImpl`); no other caller exists; `--impl` (`:366–369`) names the Core
  `.impl` file, not this record; the only environment variable the producer reads is `CORELIB_PATH`
  (`backend/common/cerbcore.ml:164`).
- The Lean side: `lean_frontend/CerberusImpl.lean:111–117` — `is_signed_ity` is a closed definition with `.Char0 => true`;
  `CerbDecode.lean:60–66` wraps a decoded character constant into `[-128, 127]` or `[0, 255]` by it. The driver's switch
  set is `PNVI_ae_udi | inner_arg_temps` (the refusal text at `Main.lean:1555–1560`); no flag selects the implementation.
- Where a desugar-time character constant passes through it: `frontend/model/cabs_to_ail.lem` — a `case` label
  (`CabsScase`, `:3764`), an array size (`ADeclSize_expression`, `:1908`), an enumerator's value (`:2772`), GNU
  `__builtin_choose_expr`'s condition (`:2541`), each through `evaluate_integer_constant_expression` (`:1127–1143`), whose
  mini-pipeline (`mini_pipeline.lem:124`) elaborates the expression to Core — `translation.lem:210–212`,
  `Decode.decode_character_constant str` — and runs it; the decoder's final wrap (`ocaml_frontend/decode.ml:201–219`,
  `CerbDecode.lean:157–158`) is where the signedness enters. A character constant in a run-time expression goes through
  the same decoder at elaboration (`translation.lem:3006`).

## What is asked

A way to run the producer and the Lean driver under `HafniumImpl` for the same input, selected per run: a producer flag
(an implementation name beside the Core `.impl` file, or a `--char-unsigned`; the Morello line at `main.ml:135` is the
precedent for calling `set` from the driver) and the same flag on the Lean driver, with the implementation record a
parameter of the semantics in the shape cerberus-lean's own TODO describes (an instance-implicit reader in the shape of
the switch set, every transitive reader binding it). The two engines under the same implementation should agree on the
Cabs JSON and on the Core; a differential lane under `HafniumImpl` is the check. The consumer's acceptance witnesses
(cerberus-caesium `AilToCaesium/tests/acceptance/a12_char_case.c`, `a13_char_array.c`, today recorded as differing) then
print RefinedC's values byte for byte.

Not asked: a change of the default (`DefaultImpl` stays; every existing result of cerberus-lean is under it), or a re-pin
for this alone (the consumer's ask of 2026-10-16 stands: sequenced with the next functional re-pin).
