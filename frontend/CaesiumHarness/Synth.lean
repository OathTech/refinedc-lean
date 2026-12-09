/-
frontend/CaesiumHarness/Synth.lean — ARGUMENT SYNTHESIS for a function run without a caller `main`:
the arguments come from the function's RefinedC SPECIFICATION types (`rc::args`, as the port parses them
into `RcAnnot.TypeExpr`) — a pointer argument gets an allocation shaped by its type, an integer argument a value in its
range — and every choice is recorded per function (the `args` column of the outcome table). The policy,
stated once here:

  * an integer argument of type `it`: the value 1 (in range for every `it`); a literal refinement `(k) @ int<it>` pins
    the value to `k`; a `_Bool` argument or field: `false` (equally a value
    in its range, and it leaves a spinlock free; `true` holds every lock and spins eleven functions to fuel exhaustion);
  * a pointer argument: `null` ↦ NULL; `optional<T, null>`/`optionalO<λ…, T>` ↦ T at the top level (the present
    case) and NULL inside a pointee (so a list has one node, a tree one node); `&own<T>`/`&shr<T>`/`&frac…<T>` ↦ a fresh
    block shaped by T; a typedef name ↦ its body (`...` the struct it annotates); the block's CONTENTS by the same rules
    on the pointee's layout: `int<it>` a value in range, `uninit<ly>` poison, `zeroed<ly>` zeros, a struct its members
    by their `rc::field` annotations, an array one element per element the spec lists (else one element);
  * a spec type the synthesis does not understand (`place<p>`, `tyfold`, a Coq-defined type such as `spinlock<γ>`, …)
    falls back to the argument's C TYPE: the pointee's layout with layout-only contents (ints 1, an unannotated pointer
    field NULL, structs by layout), recorded as `(C)` in the choice;
  * a `void *` argument of a function WITHOUT a specification
    gets a fresh ONE-BYTE POISON block (F-1: `copy_alloc_id` and its like exercise the allocation-id rule instead of
    counting as vacuous rows), recorded `(no spec: 1B poison)`; a TYPE VARIABLE of the function's `rc::parameters` as
    a pointee (F-2) gets a poison block of the C pointee when it is not `void`, else NULL, recorded `(type var: …)`; a
    pointee nested past `maxDepth` levels (F-3, a recursive type never optional in the spec) is NULL, KNOWINGLY outside
    the specification, recorded `(past bound: NULL, outside the spec)` — the outcome shows it and the row says so;
  * `function_ptr` arguments, `&tagged`, a layout term over a spec variable with a `void *` C type, `place<p>`
    have no synthesis: the function is NOT RUN with the reason naming the argument — never a default.

Every "cannot" is an `Except` error that becomes the function's `NOT-RUN` reason; nothing is worked around silently;
every departure from the specification is a note on the shape (`Shape.notes`), one finding line per function.
-/
import CaesiumHarness.SyntaxMap
import RefinedCFrontend.RcAnnotAst
set_option autoImplicit false

namespace CaesiumHarness
open RefinedC.Caesium
open RefinedCFrontend
open RefinedCFrontend.RcAnnot (TypeExpr TypeExprArg CoqExpr QuotElt MemberAnnot Typedef)

/-- The shape of a synthesised value: what is recorded, before any block is allocated. -/
inductive Shape where
  | int (it : int_type) (n : Int)
  | bool (b : Bool)
  /-- `none`: NULL; `some (ly, sh)`: a fresh block of layout `ly` holding `sh`; `note`: how the choice departed from the
  spec (`""` when it did not): `(C)`, `(no spec: 1B poison)`, `(type var: C poison)`, `(type var: NULL)`,
  `(past bound: NULL, outside the spec)`, `(fnptr field: NULL)` -/
  | ptr (target : Option (layout × Shape)) (note : String)
  | poison (n : Nat)
  | zeros (n : Nat)
  /-- one shape per `sl_members` entry (padding entries poison) -/
  | struct (name : String) (fields : List (Option String × Shape))
  | array (elems : List Shape)

/-- The choice, for the record. -/
partial def Shape.render : Shape → String
  | .int _ n => toString n
  | .bool b => toString b
  | .ptr none note => s!"NULL{note}"
  | .ptr (some (ly, sh)) note => s!"&{note}[{ly.ly_size}B]{sh.render}"
  | .poison n => s!"poison({n})"
  | .zeros n => s!"zero({n})"
  | .struct name fields =>
    let fs := fields.filterMap fun (n, sh) => n.map fun n => s!"{n}={sh.render}"
    name ++ "{" ++ ", ".intercalate fs ++ "}"
  | .array elems => s!"[{", ".intercalate (elems.map Shape.render)}]"

/-- The notes of a shape: every departure from the specification it records, deduplicated. -/
partial def Shape.notes : Shape → List String
  | .ptr target note =>
    let inner := match target with | some (_, sh) => sh.notes | none => []
    (if note == "" then inner else note :: inner).eraseDups
  | .struct _ fields => (fields.foldl (fun acc (_, sh) => acc ++ sh.notes) []).eraseDups
  | .array elems => (elems.foldl (fun acc sh => acc ++ sh.notes) []).eraseDups
  | _ => []

/-- The bytes of a shape, allocating its blocks (`HeapAlloc`) in the stepper's state. -/
partial def Shape.materialise (sh : Shape) (es : Exec.ExecState) : Except String (val × Exec.ExecState) :=
  match sh with
  | .int it n =>
    match val_of_Z n it none with
    | some v => pure (v, es)
    | none => throw s!"the integer {n} is not in the range of its type"
  | .bool b => pure (val_of_bool b, es)
  | .ptr none _ => pure (NULL, es)
  | .ptr (some (ly, inner)) _ => do
    let (v, es) ← inner.materialise es
    if v.length != ly.ly_size then throw s!"a block's contents ({v.length} bytes) do not fit its layout ({ly.ly_size} bytes)"
    match Exec.alloc_new_block? es HeapAlloc ly v with
    | some (l, es) => pure (val_of_loc l, es)
    | none => throw "the allocation of an argument's block failed"
  | .poison n => pure (replicate n MPoison, es)
  | .zeros n => pure (replicate n (MByte byte0 none), es)
  | .struct _ fields => do
    let mut acc : val := []
    let mut es := es
    for (_, f) in fields do
      let (v, es') ← f.materialise es
      acc := acc ++ v; es := es'
    pure (acc, es)
  | .array elems => do
    let mut acc : val := []
    let mut es := es
    for e in elems do
      let (v, es') ← e.materialise es
      acc := acc ++ v; es := es'
    pure (acc, es)

/-- The synthesis environment of a source. -/
structure SynthEnv where
  t : StructTable
  /-- the port's struct declarations (member annotations, member layouts, the struct typedefs) -/
  decls : List (String × CoqAst.StructDecl)
  /-- the comment typedefs (`//@rc::typedef`) -/
  typedefs : List Typedef
  /-- the C pointee layout of a struct's pointer-typed member: `struct → member → layout` (none for `void *` and
  function pointers) -/
  fieldPointee : String → String → Option CoqAst.Layout
  /-- the function's `rc::parameters` names: a spec type that is one of them is a TYPE VARIABLE (F-2) -/
  typeVars : List String := []
  maxDepth : Nat := 3

/-- The text of a `coq_expr` (an identifier, or a `{…}` term's plain pieces). -/
def coqExprText : CoqExpr → String
  | .ident x => x
  | .all elts => String.join (elts.map fun e => match e with | .plain s => s | .anti _ => "{…}")

instance : Inhabited TypeExpr := ⟨.dots⟩

/-- String helpers (this toolchain's `String.trim`/`drop` return slices). -/
def strTrim (s : String) : String :=
  String.ofList (((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse)
def strDrop (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)
/-- `(…)` stripped once. -/
def unparen (s : String) : String :=
  let s := strTrim s
  if s.startsWith "(" && s.endsWith ")" then strTrim (String.ofList ((s.toList.drop 1).dropLast)) else s

/-- A type argument as a type expression (`λ` arguments give their body). -/
partial def argType : TypeExprArg → TypeExpr
  | .expr ty => ty
  | .lambda _ _ a => argType a

/-- The names a `λ` argument binds (`optionalO<λ (ty, l). …>`): type variables within its body (F-2). -/
partial def argVars : TypeExprArg → List String
  | .expr _ => []
  | .lambda p _ a => p ++ argVars a

/-- The environment with a `λ` argument's names as type variables. -/
def SynthEnv.withVars (env : SynthEnv) (a : TypeExprArg) : SynthEnv :=
  { env with typeVars := env.typeVars ++ argVars a }

/-- The name a `coq_expr`/`params x []` type names, if it is a bare identifier. -/
def bareName : TypeExpr → Option String
  | .params x [] => some x
  | .coq (.ident x) => some x
  | .coq (.all [.plain s]) => some (strTrim s)
  | _ => none

/-- A layout named in a spec type (`void*`, an int type, `struct_X`, `union_X`, `bool_layout`, `void_layout`). -/
partial def layoutOfName (env : SynthEnv) (s : String) : MapM layout := do
  let s := unparen s
  if s == "void*" then pure void*
  else if s == "bool_layout" then pure bool_layout
  else if s == "void_layout" then pure void_layout
  else match intTypeOfName s with
  | some it => pure (it_layout it)
  | none =>
    if s.startsWith "struct_" then pure (layout_of (← env.t.struct? (strDrop s 7)))
    else if s.startsWith "union_" then pure (ul_layout (← env.t.union? (strDrop s 6)))
    else match s.splitOn " " with
    | ["mk_array_layout", ely, n] =>
      match n.toNat? with
      | some n => pure (mk_array_layout (← layoutOfName env ely) n)
      | none => throw s!"the layout term `{s}` has a non-literal array size"
    | _ => throw s!"the layout term `{s}` is not a layout the synthesis knows"

/-- The struct a typedef'd name annotates (`[[rc::typedef("X : …")]]` on a struct), with the typedef's body. -/
def structTypedef (env : SynthEnv) (x : String) : Option (String × TypeExpr) :=
  env.decls.findSome? fun (sname, d) =>
    match d.annot with
    | some (.basic a) => match a.typedef with
      | some (id, body) => if id == x then some (sname, body) else none
      | none => none
    | _ => none

/-- A comment typedef (`//@rc::typedef (params) @ X := body`). -/
def commentTypedef (env : SynthEnv) (x : String) : Option TypeExpr :=
  (env.typedefs.find? fun td => td.id == x).map (·.body)

/-- The integer a literal refinement pins (`(k) @ int<it>`). -/
def literalOf : CoqExpr → Option Int
  | .ident s => s.toInt?
  | .all [.plain s] => (unparen s).toInt?
  | _ => none

/-- A readable form of a spec type, for messages and the record. -/
partial def renderSpec : TypeExpr → String
  | .refine e ty => s!"{coqExprText e} @ {renderSpec ty}"
  | .dots => "..."
  | .exists _ _ ty => s!"∃. {renderSpec ty}"
  | .constr ty _ => s!"{renderSpec ty} & …"
  | .params id [] => id
  | .params id args => s!"{id}<{", ".intercalate (args.map fun a => renderSpec (argType a))}>"
  | .list tys => s!"[{"; ".intercalate (tys.map renderSpec)}]"
  | .coq e => coqExprText e

def describeIt (it : int_type) : String :=
  s!"{if it.it_signed then "i" else "u"}{bytes_per_int it * 8}"

/-- The kind a spec type's head fixes: `int` for the integer types, `ptr` for the pointer types, none otherwise. -/
partial def specKind : TypeExpr → Option String
  | .refine _ ty | .exists _ _ ty | .constr ty _ => specKind ty
  | .params k _ | .coq (.ident k) =>
    if ["int", "boolean", "builtin_boolean", "bitfield", "bitfield_raw"].contains k then some "int"
    else if ["&own", "&shr", "null", "optional", "optionalO", "&tagged", "function_ptr"].contains k || k.startsWith "&frac" then some "ptr"
    else none
  | _ => none

mutual
/-- The shape of a value of a known Caesium-side layout `ly` (from the port's `Layout`), the spec `spec` refining its
contents where it says something; `dots` is the struct a typedef body's `...` means. -/
partial def shapeOfLayout (env : SynthEnv) (depth : Nat) (dots : Option String) (ly : CoqAst.Layout)
    (spec : Option TypeExpr) (cPointee : Option CoqAst.Layout) : MapM (layout × Shape) := do
  -- a spec type of the wrong KIND for the argument's layout (an integer type on a pointer, a
  -- pointer type on an integer) is a finding, never a silent default (RefinedC's `btree_insert` has its `rc::args`
  -- concatenated out of order)
  match spec >>= specKind, ly with
  | some "int", .lPtr | some "ptr", .lInt _ | some "ptr", .lBool =>
    throw s!"the spec type `{renderSpec spec.get!}` is of the wrong kind for the argument's layout (a spec/argument mismatch)"
  | _, _ => pure ()
  match ly with
  | .lVoid => pure (void_layout, .poison 0)
  | .lBool => pure (bool_layout, .bool false)
  | .lInt it =>
    let it := mapIntType it
    let n : Int := match spec with
      | some (.refine e _) => (literalOf e).getD 1
      | _ => 1
    if (val_of_Z n it none).isNone then throw s!"the literal {n} is out of the range of {describeIt it}"
    pure (it_layout it, .int it n)
  | .lPtr => do
    let target ← pointerTarget env depth dots spec cPointee
    pure (void*, target)
  | .lStruct s true => do
    let ul ← env.t.union? s
    pure (ul_layout ul, .poison (ul_layout ul).ly_size)
  | .lStruct s false => shapeOfStruct env depth s (spec.bind positionalFieldSpecs)
  | .lArray l n => do
    let n := n.toNat?.getD 1
    let (ely, esh) ← shapeOfLayout env depth dots l none none
    pure (mk_array_layout ely n, .array (List.replicate n esh))

/-- The field types a `struct<struct_X, [T1; …]>` spec lists, positionally over the named members. -/
partial def positionalFieldSpecs (spec : TypeExpr) : Option (List TypeExpr) :=
  match spec with
  | .refine _ ty | .exists _ _ ty | .constr ty _ => positionalFieldSpecs ty
  | .params "struct" [_, .expr (.list tys)] => some tys
  | _ => none

/-- A struct's shape: its printed members in order, padding poison, each named member by its `rc::field` annotation
(or the positional spec), its C pointee layout the fallback for pointer members. -/
partial def shapeOfStruct (env : SynthEnv) (depth : Nat) (s : String) (fieldSpecs : Option (List TypeExpr)) :
    MapM (layout × Shape) := do
  let sl ← env.t.struct? s
  let some (_, decl) := env.decls.find? (·.1 == s) | throw s!"struct_{s}: no declaration"
  let mut fields : List (Option String × Shape) := []
  let mut i := 0
  for (name, mly) in sl.sl_members do
    match name with
    | none => fields := fields ++ [(none, .poison mly.ly_size)]
    | some f =>
      let some (_, (annot, _, fly)) := decl.members.find? (·.1 == f) | throw s!"struct_{s}: member {f} undeclared"
      let spec : Option TypeExpr :=
        match fieldSpecs with
        | some tys => tys[i]?
        | none => match annot with | some (.field ty) => some ty | _ => none
      let (_, sh) ← shapeOfLayout env depth (some s) fly spec (env.fieldPointee s f)
      fields := fields ++ [(some f, sh)]
      i := i + 1
  pure (layout_of sl, .struct s fields)

/-- What a pointer points at, from its spec type (the policy above), the C pointee layout as the fallback. -/
partial def pointerTarget (env : SynthEnv) (depth : Nat) (dots : Option String) (spec : Option TypeExpr)
    (cPointee : Option CoqAst.Layout) : MapM Shape := do
  -- `Except` is strict: the fallback is a function, evaluated only where taken (an eager `let` recursed without bound)
  let byC : Unit → MapM Shape := fun _ => do
    match cPointee with
    | some cly => do
      let (ly, sh) ← shapeOfLayout env (depth + 1) dots cly none none
      pure (.ptr (some (ly, sh)) "(C)")
    | none =>
      -- F-1: a `void *` argument with no specification gets a fresh one-byte poison block
      if depth == 0 then pure (.ptr (some (Layout 1 0, .poison 1)) "(no spec: 1B poison)")
      else throw "a pointer with no shape: no spec type the synthesis understands and a `void *` (or function) C type"
  -- F-3: past the nesting bound the pointer is NULL, knowingly outside the specification
  if depth > env.maxDepth then pure (.ptr none "(past bound: NULL, outside the spec)") else
  match spec with
  -- no spec: an argument's pointee by its C type; a pointer FIELD without an annotation is NULL (the C type says nothing
  -- about ownership, and a block would recurse through every self-referential struct)
  | none => if depth > 0 then pure (.ptr none "(C)") else byC ()
  | some spec =>
    match spec with
    | .refine _ ty | .exists _ _ ty | .constr ty _ => pointerTarget env depth dots (some ty) cPointee
    -- the pointer's own value is uninitialised / zero
    | .params "uninit" _ => pure (.poison bytes_per_addr)
    | .params "zeroed" _ => pure (.zeros bytes_per_addr)
    -- a function pointer: no code to point at — NULL inside a pointee (a field), no synthesis for an argument
    | .params "function_ptr" _ =>
      if depth > 0 then pure (.ptr none "(fnptr field: NULL)") else throw "function_ptr: no synthesis (there is no code to point at)"
    | .params "at_value" [_, .expr ty] | .params "own_constrained" [_, .expr ty] => pointerTarget env depth dots (some ty) cPointee
    | .params "immovable" [a] => pointerTarget (env.withVars a) depth dots (some (argType a)) cPointee
    | .params "null" [] => pure (.ptr none "")
    | .params "optional" (a :: _) | .params "optionalO" (a :: _) =>
      if depth > 0 then pure (.ptr none "") else pointerTarget (env.withVars a) depth dots (some (argType a)) cPointee
    | .params k [a] =>
      if k == "&own" || k == "&shr" || k.startsWith "&frac" then ownedPointee env depth dots (argType a) cPointee
      else resolveName env depth dots k cPointee
    | .params k (_ :: a :: _) =>
      if k.startsWith "&frac" then ownedPointee env depth dots (argType a) cPointee
      else resolveName env depth dots k cPointee
    | .params k [] => resolveName env depth dots k cPointee
    | .coq (.ident k) => resolveName env depth dots k cPointee
    | .dots =>
      match dots with
      | some s => do let (ly, sh) ← shapeOfStruct env (depth + 1) s none; pure (.ptr (some (ly, sh)) "")
      | none => throw "`...` outside a struct typedef"
    | _ => byC ()

/-- The layout-only shape of a layout NAME (`void*` a NULL pointer inside a pointee, an int type the value 1, a struct
by its members' annotations, a union poison, `mk_array_layout X n` n elements). -/
partial def shapeOfLayoutName (env : SynthEnv) (depth : Nat) (dots : Option String) (s : String) :
    MapM (layout × Shape) := do
  let s := unparen s
  if s == "void*" then pure (void*, if depth > 0 then .ptr none "(C)" else .poison bytes_per_addr)
  else if s == "bool_layout" then pure (bool_layout, .bool false)
  else if s == "void_layout" then pure (void_layout, .poison 0)
  else match intTypeOfName s with
  | some it => pure (it_layout it, .int it 1)
  | none =>
    if s.startsWith "struct_" then shapeOfStruct env depth (strDrop s 7) none
    else if s.startsWith "union_" then do let ul ← env.t.union? (strDrop s 6); pure (ul_layout ul, .poison (ul_layout ul).ly_size)
    else match s.splitOn " " with
    | ["mk_array_layout", ely, n] =>
      match n.toNat? with
      | some n => do let (ly, sh) ← shapeOfLayoutName env depth dots ely; pure (mk_array_layout ly n, .array (List.replicate n sh))
      | none => throw s!"the layout term `{s}` has a non-literal array size"
    | _ => throw s!"the layout term `{s}` is not a layout the synthesis knows"

/-- The head name of a spec type after its refinements, existentials and constraints. -/
partial def headName : TypeExpr → Option String
  | .refine _ ty | .exists _ _ ty | .constr ty _ => headName ty
  | .params k _ => some k
  | .coq (.ident k) => some k
  | _ => none

/-- F-2: a type variable as a pointee — a poison block of the C pointee when it is not `void`, else NULL. -/
partial def typeVarPointee (env : SynthEnv) (cPointee : Option CoqAst.Layout) : MapM Shape := do
  match cPointee with
  | some cly => do let ly ← mapLayout env.t cly; pure (.ptr (some (ly, .poison ly.ly_size)) "(type var: C poison)")
  | none => pure (.ptr none "(type var: NULL)")

/-- `&own<T>`/`&shr<T>`/`&frac…<T>`: a fresh block shaped by `T`; a type variable `T` by F-2. -/
partial def ownedPointee (env : SynthEnv) (depth : Nat) (dots : Option String) (ty : TypeExpr)
    (cPointee : Option CoqAst.Layout) : MapM Shape := do
  match headName ty with
  | some k => if env.typeVars.contains k then typeVarPointee env cPointee else do
    let (ly, sh, byC) ← shapeOfSpec env (depth + 1) dots ty cPointee
    pure (.ptr (some (ly, sh)) (if byC then "(C)" else ""))
  | none => do
    let (ly, sh, byC) ← shapeOfSpec env (depth + 1) dots ty cPointee
    pure (.ptr (some (ly, sh)) (if byC then "(C)" else ""))

/-- A named pointee type: a typedef name resolves to its body; a type variable by F-2; anything else is the C fallback. -/
partial def resolveName (env : SynthEnv) (depth : Nat) (dots : Option String) (k : String)
    (cPointee : Option CoqAst.Layout) : MapM Shape := do
  if env.typeVars.contains k then typeVarPointee env cPointee else
  match structTypedef env k with
  | some (sname, body) => pointerTarget env depth (some sname) (some body) cPointee
  | none =>
    match commentTypedef env k with
    | some body => pointerTarget env depth dots (some body) cPointee
    | none =>
      match cPointee with
      | some cly => do
        let (ly, sh) ← shapeOfLayout env (depth + 1) dots cly none none
        pure (.ptr (some (ly, sh)) "(C)")
      | none => throw s!"the spec type `{k}` has no synthesis and the C pointee type gives no shape"

/-- The shape of a VALUE of spec type `spec` (the pointee of an `&own`): its layout and contents, and whether the C
type's layout-only shape was used because the spec gave none. -/
partial def shapeOfSpec (env : SynthEnv) (depth : Nat) (dots : Option String) (spec : TypeExpr)
    (cPointee : Option CoqAst.Layout) : MapM (layout × Shape × Bool) := do
  let byC : Unit → MapM (layout × Shape × Bool) := fun _ => do
    match cPointee with
    | some cly => do let (ly, sh) ← shapeOfLayout env depth dots cly (some spec) none; pure (ly, sh, true)
    | none => throw s!"the pointee type `{renderSpec spec}` has no synthesis and the C type gives no shape"
  -- a spec-side resolution that fails on a layout term (a spec variable, a Coq function of one) falls back to the C type
  let orC (r : MapM (layout × Shape)) : MapM (layout × Shape × Bool) :=
    match r with
    | .ok (ly, sh) => pure (ly, sh, false)
    | .error msg => if cPointee.isSome then byC () else throw msg
  match spec with
  | .refine e ty =>
    match ty with
    | .params "int" [a] => orC do
      match bareName (argType a) >>= intTypeOfName with
      | some it =>
        let n := (literalOf e).getD 1
        if (val_of_Z n it none).isNone then throw s!"the literal {n} is out of the range of {describeIt it}"
        pure (it_layout it, Shape.int it n)
      | none => throw s!"int<{renderSpec (argType a)}>: not an int type name"
    | _ => shapeOfSpec env depth dots ty cPointee
  | .exists _ _ ty | .constr ty _ => shapeOfSpec env depth dots ty cPointee
  | .params "int" [a] => orC do
    match bareName (argType a) >>= intTypeOfName with
    | some it => pure (it_layout it, Shape.int it 1)
    | none => throw s!"int<{renderSpec (argType a)}>: not an int type name"
  | .params "boolean" [a] => orC do
    match bareName (argType a) >>= intTypeOfName with
    | some it => pure (it_layout it, Shape.int it 1)
    | none => throw s!"boolean<{renderSpec (argType a)}>: not an int type name"
  | .params "builtin_boolean" [] => pure (bool_layout, Shape.bool false, false)
  | .params "uninit" [a] => orC do
    match bareName (argType a) with
    | some s => let ly ← layoutOfName env s; pure (ly, Shape.poison ly.ly_size)
    | none => throw s!"uninit<{renderSpec (argType a)}>: the layout term is not a name the synthesis knows"
  | .params "zeroed" [a] => orC do
    match bareName (argType a) with
    | some s => let ly ← layoutOfName env s; pure (ly, Shape.zeros ly.ly_size)
    | none => throw s!"zeroed<{renderSpec (argType a)}>: the layout term is not a name the synthesis knows"
  | .params "struct" (a :: rest) => orC do
    match bareName (argType a) with
    | some s =>
      if s.startsWith "struct_" then
        shapeOfStruct env depth (strDrop s 7) (match rest with | [.expr (.list tys)] => some tys | _ => none)
      else throw s!"struct<{s}, …>: not a struct_ name"
    | none => throw "struct<…>: the struct layout is not a name"
  | .params "array" (a :: rest) => orC do
    match bareName (argType a) with
    | some s =>
      let ely ← layoutOfName env s
      match rest with
      | [.expr (.list tys)] => do
        let mut elems : List Shape := []
        for ty in tys do
          let (ly, sh, _) ← shapeOfSpec env depth dots ty none
          if ly.ly_size != ely.ly_size then throw "array<ly, [tys]>: an element type's layout differs from ly"
          elems := elems ++ [sh]
        pure (mk_array_layout ely tys.length, Shape.array elems)
      | _ => do
        -- a Coq-term element list (a spec variable): ONE element, shaped by the element layout's name
        let (_, esh) ← shapeOfLayoutName env depth dots s
        pure (mk_array_layout ely 1, Shape.array [esh])
    | none => throw s!"array<{renderSpec (argType a)}, …>: the element layout is not a name the synthesis knows"
  | .params "malloced" [_, a] | .params "malloced_early" [_, a] => shapeOfSpec env depth dots (argType a) cPointee
  | .params "at_value" [_, .expr ty] | .params "own_constrained" [_, .expr ty] => shapeOfSpec env depth dots ty cPointee
  | .params "immovable" [a] => shapeOfSpec (env.withVars a) depth dots (argType a) cPointee
  | .params "null" [] | .params "optional" _ | .params "optionalO" _ | .params "&own" _ | .params "&shr" _
  | .params "function_ptr" _ => do
    let target ← pointerTarget env depth dots (some spec) none
    pure (void*, target, false)
  | .params k _ =>
    if k.startsWith "&frac" then do
      let target ← pointerTarget env depth dots (some spec) none
      pure (void*, target, false)
    else if env.typeVars.contains k then
      -- a type variable as a value type: its C layout, poison (F-2); with no C layout nothing can be said
      match cPointee with
      | some cly => do let ly ← mapLayout env.t cly; pure (ly, .poison ly.ly_size, true)
      | none => throw s!"the type variable `{k}` as a value type with no C layout"
    else
      match structTypedef env k with
      | some (sname, body) => shapeOfSpec env depth (some sname) body cPointee
      | none =>
        match commentTypedef env k with
        | some body => shapeOfSpec env depth dots body cPointee
        | none => byC ()
  | .coq (.ident k) =>
    match structTypedef env k with
    | some (sname, body) => shapeOfSpec env depth (some sname) body cPointee
    | none => match commentTypedef env k with
      | some body => shapeOfSpec env depth dots body cPointee
      | none => byC ()
  | .dots =>
    match dots with
    | some s => do let (ly, sh) ← shapeOfStruct env depth s none; pure (ly, sh, false)
    | none => throw "`...` outside a struct typedef"
  | _ => byC ()

end

/-- One argument's shape: its port layout, its spec type (if the function has one), its C pointee layout. -/
def shapeOfArg (env : SynthEnv) (ly : CoqAst.Layout) (spec : Option TypeExpr) (cPointee : Option CoqAst.Layout) :
    MapM Shape := do
  pure (← shapeOfLayout env 0 none ly spec cPointee).2

end CaesiumHarness
