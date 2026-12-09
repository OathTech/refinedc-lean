/-
frontend/CaesiumHarness/Globals.lean — THE GLOBAL VARIABLES' INITIAL VALUES: taken from
the C sources THROUGH THE PIPELINE — the typed Ail's `object_definitions` (the initialiser expression the desugarer and
the typing produced), evaluated here over the global's layout; zero-initialisation (C's rule for a file-scope object
without an initialiser, §6.7.9#10) exactly where no initialiser exists. Recorded per global (the `GlobalVar.record`).
The ADDRESS of a global of the same unit — `&g`, `&g.m` (a member path into a struct or union) — evaluates to that
global's location: the prologue allocates every
global's block before any initialiser is evaluated (`Harness.assemble`), so the location is known, and the value is
`val_of_loc` of it at the member's offset (`offset_of` over the struct's `sl_members`; a union member is at 0).
The desugarer's zero constant for a UNION without an initialiser (`ConstantUnion`: one member's constant, zero beyond
it) is read like a struct's, so that zero-initialisation holds of union globals too.
The evaluator fails closed: an initialiser it cannot evaluate (a string literal, a character constant, a union brace
initialiser of the source, the address of anything but a global or its member — an element `&g[i]`, a function — an
arbitrary expression) is a FINDING, the global's bytes are then POISON (every read of it is stuck, visibly) and the
finding names the global.
-/
import CaesiumHarness.SyntaxMap
import RefinedCFrontend.AilToCoq
set_option autoImplicit false

namespace CaesiumHarness
open RefinedC.Caesium
open RefinedCFrontend

/-- A global variable of the source, as the prologue allocates it. -/
structure GlobalVar where
  name : String
  layout : layout
  value : val
  /-- the record of the choice: `zero (no initialiser)`, `init …`, or `init UNEVALUABLE … (poison)` -/
  record : String
  finding : Option String := none

/-- An integer the initialiser denotes (a constant expression of integer type). -/
partial def evalIntInit (e : expression genTypeCategory) : MapM Int :=
  match e with
  | .AnnotatedExpression _ _ _ e_ =>
    match e_ with
    | .AilEconst (.ConstantInteger (.IConstant n _ _)) => pure n
    | .AilEconst (.ConstantPredefined .PConstantFalse) => pure 0
    | .AilEconst (.ConstantPredefined .PConstantTrue) => pure 1
    | .AilEunary .Minus e1 => do pure (- (← evalIntInit e1))
    | .AilEunary .Plus e1 => evalIntInit e1
    | .AilEcast _ _ e1 | .AilEannot _ e1 | .AilEcompound _ _ e1 | .AilErvalue e1 | .AilEatomic e1 => evalIntInit e1
    | _ => throw s!"not an integer constant expression ({ctorName e_})"
where
  ctorName : expression_ genTypeCategory → String
    | .AilEunary _ _ => "AilEunary" | .AilEbinary _ _ _ => "AilEbinary" | .AilEassign _ _ => "AilEassign"
    | .AilEcompoundAssign _ _ _ => "AilEcompoundAssign" | .AilEcond _ _ _ => "AilEcond" | .AilEcast _ _ _ => "AilEcast"
    | .AilEcall _ _ => "AilEcall" | .AilEassert _ => "AilEassert" | .AilEoffsetof _ _ => "AilEoffsetof"
    | .AilEgeneric _ _ _ => "AilEgeneric" | .AilEarray _ _ _ => "AilEarray" | .AilEstruct _ _ => "AilEstruct"
    | .AilEunion _ _ _ => "AilEunion" | .AilEcompound _ _ _ => "AilEcompound" | .AilEmemberof _ _ => "AilEmemberof"
    | .AilEmemberofptr _ _ => "AilEmemberofptr" | .AilEbuiltin _ => "AilEbuiltin" | .AilEstr _ => "AilEstr"
    | .AilEconst _ => "AilEconst" | .AilEident _ => "AilEident" | .AilEsizeof _ _ => "AilEsizeof"
    | .AilEsizeof_expr _ => "AilEsizeof_expr" | .AilEalignof _ _ => "AilEalignof" | .AilEannot _ _ => "AilEannot"
    | .AilEva_start _ _ => "AilEva_start" | .AilEva_arg _ _ => "AilEva_arg" | .AilEva_copy _ _ => "AilEva_copy"
    | .AilEva_end _ => "AilEva_end" | .AilEprint_type _ => "AilEprint_type" | .AilEbmc_assume _ => "AilEbmc_assume"
    | .AilEreg_load _ => "AilEreg_load" | .AilErvalue _ => "AilErvalue" | .AilEarray_decay _ => "AilEarray_decay"
    | .AilEfunction_decay _ => "AilEfunction_decay" | .AilEatomic _ => "AilEatomic"
    | .AilEgcc_statement _ _ => "AilEgcc_statement" | .AilEinvalid _ _ => "AilEinvalid"
    | .AilElabel_addressGNU _ => "AilElabel_addressGNU"

/-- An integer constant into a scalar layout (`0` into a pointer is NULL). -/
def intInto (ly : CoqAst.Layout) (n : Int) : MapM val :=
  match ly with
  | .lInt it =>
    match val_of_Z n (mapIntType it) none with
    | some v => pure v
    | none => throw s!"the initialiser {n} is out of the range of its type"
  | .lBool => pure (val_of_bool (n != 0))
  | .lPtr => if n == 0 then pure NULL else throw s!"an integer {n} initialises a pointer"
  | _ => throw "an integer initialises a non-scalar"

/-- The bytes of a `constant` at a layout (the desugarer's own constants: the zero aggregates it supplies for file-scope
objects without an initialiser, `ConstantStruct`/`ConstantArray` member by member, omitted members zero). -/
partial def evalConst (t : StructTable) (decls : List (String × CoqAst.StructDecl)) (ly : CoqAst.Layout) :
    constant → MapM val
  | .ConstantNull => match ly with | .lPtr => pure NULL | _ => throw "NULL initialises a non-pointer"
  | .ConstantInteger (.IConstant n _ _) => intInto ly n
  | .ConstantInteger (.IConstantMax _) | .ConstantInteger (.IConstantMin _) => throw "an INT_MAX/INT_MIN constant initialiser"
  | .ConstantPredefined .PConstantFalse => intInto ly 0
  | .ConstantPredefined .PConstantTrue => intInto ly 1
  | .ConstantStruct tag fields =>
    match ly with
    | .lStruct s false => do
      if AilToCoq.symToStr tag != s then throw s!"a struct {AilToCoq.symToStr tag} constant at the layout of struct {s}"
      let sl ← t.struct? s
      let some (_, decl) := decls.find? (·.1 == s) | throw s!"struct_{s}: no declaration"
      let mut acc : val := []
      for (name, mly) in sl.sl_members do
        match name with
        | none => acc := acc ++ replicate mly.ly_size (MByte byte0 none)
        | some f =>
          let some (_, (_, _, fly)) := decl.members.find? (·.1 == f) | throw s!"struct_{s}: member {f} undeclared"
          match fields.find? fun (id, _) => AilToCoq.idToStr id == f with
          | some (_, c) => acc := acc ++ (← evalConst t decls fly c)
          | none => acc := acc ++ replicate (← mapLayout t fly).ly_size (MByte byte0 none)
      pure acc
    | _ => throw "a struct constant at a non-struct layout"
  | .ConstantArray _ cs =>
    match ly with
    | .lArray ely n => do
      let n := n.toNat?.getD cs.length
      let mut acc : val := []
      let mut i := 0
      for c in cs do
        if i < n then acc := acc ++ (← evalConst t decls ely c)
        i := i + 1
      let esz := (← mapLayout t ely).ly_size
      while i < n do
        acc := acc ++ replicate esz (MByte byte0 none); i := i + 1
      pure acc
    | _ => throw "an array constant at a non-array layout"
  | .ConstantUnion tag m c =>
    -- the desugarer's constant for a union: one member's constant at offset 0, the bytes beyond it zero
    -- (so that a union global without an initialiser is zero-initialised, not poison)
    match ly with
    | .lStruct s true => do
      if AilToCoq.symToStr tag != s then throw s!"a union {AilToCoq.symToStr tag} constant at the layout of union {s}"
      let some (_, decl) := decls.find? (·.1 == s) | throw s!"union_{s}: no declaration"
      let f := AilToCoq.idToStr m
      let some (_, (_, _, fly)) := decl.members.find? (·.1 == f) | throw s!"union_{s}: member {f} undeclared"
      let v ← evalConst t decls fly c
      let size := (← mapLayout t ly).ly_size
      if v.length > size then throw s!"union_{s}: the member {f}'s constant ({v.length} bytes) exceeds the union ({size})"
      pure (v ++ replicate (size - v.length) (MByte byte0 none))
    | _ => throw "a union constant at a non-union layout"
  | .ConstantIndeterminate _ => throw "an indeterminate constant"
  | .ConstantFloating _ => throw "a floating constant"
  | .ConstantCharacter _ => throw "a character constant"

/-- The global an lvalue path under `&` names and the byte offset of the path: `g` is `(g, 0)`; `g.m` adds the offset
of `m` in the struct that `g`'s own type annotation names (`GenLValueType … (Struct s)`, read as the port's `structData`
reads it; `offset_of` over the layout's `sl_members`, padding included), a union member adding 0; annotations through.
Any other lvalue — an element `g[i]` (an indirection in Ail), a compound literal, a function — is refused with its
constructor named: the finding. -/
partial def addrPath (t : StructTable) (e : expression genTypeCategory) : MapM (String × Nat) :=
  match e with
  | .AnnotatedExpression _ _ _ e_ =>
    match e_ with
    | .AilEident sym => pure (AilToCoq.symToStr sym, 0)
    | .AilEmemberof e1 id => do
      let (g, off) ← addrPath t e1
      let f := AilToCoq.idToStr id
      match e1 with
      | .AnnotatedExpression gtc _ _ _ =>
        match gtc with
        | .GenLValueType _ (.Ctype _ (.Struct s)) _ =>
          let sl ← t.struct? (AilToCoq.symToStr s)
          let some moff := offset_of sl.sl_members f
            | throw s!"struct_{AilToCoq.symToStr s}: member {f} is not in its layout"
          pure (g, off + moff)
        | .GenLValueType _ (.Ctype _ (.Union0 s)) _ => do
          let _ ← t.union? (AilToCoq.symToStr s)
          pure (g, off)
        | _ => throw s!"the member {f} of an lvalue that is not a struct or union"
    | .AilEannot _ e1 => addrPath t e1
    | _ => throw s!"the address of an lvalue that is not a global or a member path ({evalIntInit.ctorName e_})"

/-- The bytes of an initialiser at a layout: integer constants into integer and `_Bool` layouts (`0` into a pointer
is NULL), struct and array braces member by member (omitted members zero, as C does), casts, annotations and
rvalue conversions through, constants by `evalConst`; `&g` / `&g.m` of a global of the unit into a pointer layout by
`addrPath` and `locOf` (the global's block, allocated by the prologue before the initialisers are evaluated). -/
partial def evalInit (locOf : String → Option loc) (t : StructTable) (decls : List (String × CoqAst.StructDecl))
    (ly : CoqAst.Layout) (e : expression genTypeCategory) : MapM val := do
  let zerosOf (ly : CoqAst.Layout) : MapM val := do pure (replicate (← mapLayout t ly).ly_size (MByte byte0 none))
  let intInto := intInto ly
  match e with
  | .AnnotatedExpression _ _ _ e_ =>
    match e_ with
    | .AilEconst .ConstantNull => match ly with | .lPtr => pure NULL | _ => throw "NULL initialises a non-pointer"
    | .AilEconst (.ConstantInteger _) | .AilEconst (.ConstantPredefined _) | .AilEunary .Minus _ | .AilEunary .Plus _ =>
      do intInto (← evalIntInit e)
    | .AilEunary .Address e1 =>
      match ly with
      | .lPtr => do
        let (g, off) ← addrPath t e1
        let some l := locOf g | throw s!"the address of {g}, which is not a global of this unit"
        pure (val_of_loc (l.1, l.2 + off))
      | _ => throw "an address initialises a non-pointer"
    | .AilEcast _ _ e1 | .AilEannot _ e1 | .AilEcompound _ _ e1 | .AilErvalue e1 | .AilEatomic e1 =>
      evalInit locOf t decls ly e1
    | .AilEconst c => evalConst t decls ly c
    | .AilEstruct tag fields =>
      match ly with
      | .lStruct s false =>
        if AilToCoq.symToStr tag != s then throw s!"a struct {AilToCoq.symToStr tag} initialiser at the layout of struct {s}"
        let sl ← t.struct? s
        let some (_, decl) := decls.find? (·.1 == s) | throw s!"struct_{s}: no declaration"
        let mut acc : val := []
        for (name, mly) in sl.sl_members do
          match name with
          | none => acc := acc ++ replicate mly.ly_size (MByte byte0 none)
          | some f =>
            let some (_, (_, _, fly)) := decl.members.find? (·.1 == f) | throw s!"struct_{s}: member {f} undeclared"
            let init := fields.find? fun (id, _) => AilToCoq.idToStr id == f
            match init with
            | some (_, some fe) => acc := acc ++ (← evalInit locOf t decls fly fe)
            | _ => acc := acc ++ (← zerosOf fly)
        pure acc
      | _ => throw "a struct initialiser at a non-struct layout"
    | .AilEarray _ _ elems =>
      match ly with
      | .lArray ely n =>
        let n := n.toNat?.getD elems.length
        let mut acc : val := []
        let mut i := 0
        for el in elems do
          if i < n then
            match el with
            | some fe => acc := acc ++ (← evalInit locOf t decls ely fe)
            | none => acc := acc ++ (← zerosOf ely)
          i := i + 1
        while i < n do
          acc := acc ++ (← zerosOf ely); i := i + 1
        pure acc
      | _ => throw "an array initialiser at a non-array layout"
    | _ => throw s!"the initialiser is not evaluable by the harness ({evalIntInit.ctorName e_})"

end CaesiumHarness
