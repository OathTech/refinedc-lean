import RefinedCFrontend.OCaml.Hashtbl
/-!
# RefinedCFrontend.Location — `frontend/location.ml` (RefinedC 2e89846b), like for like

A location is a KEY into a pool (`Location.Pool.t`: a `Hashtbl` from keys to data plus a counter); every `fresh` call,
with or without data, consumes the next key (`Location.none` consumes one too), so the `loc_N` numbering of the
generated Coq is the exact order of the `register_loc`/`noloc` calls of the translation. `Pool.iter` is `Hashtbl.iter`
(bucket order; `OCaml.Hashtbl`). In OCaml the pools are globals (`Coq_ast.coq_locs`, `Rc_annot.rc_locs`); here a
location value is its key and the pools live in the translation state.
-/

namespace RefinedCFrontend.Location

open RefinedCFrontend.OCaml

/-- `loc_data`. -/
structure LocData where
  key : Nat
  file : String
  line1 : Int
  col1 : Int
  line2 : Int
  col2 : Int
  deriving Repr, Inhabited

/-- `Pool.t`: `Hashtbl.create 97` and `key_counter = ref (-1)`. -/
structure Pool where
  htbl : Hashtbl Nat LocData
  keyCounter : Int

/-- `Pool.make`. -/
def Pool.make : Pool := { htbl := Hashtbl.create 97, keyCounter := -1 }

/-- `Pool.fresh c pool`: increment the counter, register the data if any, return the key. -/
def Pool.fresh (c : Nat → Option LocData) (p : Pool) : Nat × Pool :=
  let key := (p.keyCounter + 1).toNat
  let p := { p with keyCounter := p.keyCounter + 1 }
  match c key with
  | none => (key, p)
  | some d => (key, { p with htbl := p.htbl.add key d })

/-- `Pool.get`. -/
def Pool.get (p : Pool) (key : Nat) : Option LocData := p.htbl.findOpt key

/-- `Pool.iter f pool` — the data in `Hashtbl.iter` order. -/
def Pool.iterOrder (p : Pool) : List LocData := p.htbl.toListIterOrder.map (·.2)

/-- `Location.t` is `int * Pool.t`; the pool being ambient, a location is its key. -/
abbrev T := Nat

/-- `Location.none pool`. -/
def none (p : Pool) : T × Pool := Pool.fresh (fun _ => Option.none) p

/-- `Location.make f l1 c1 l2 c2 pool` (lines stored +1). -/
def make (f : String) (l1 c1 l2 c2 : Int) (p : Pool) : T × Pool :=
  Pool.fresh (fun key => some { key, file := f, line1 := l1 + 1, col1 := c1, line2 := l2 + 1, col2 := c2 }) p

/-- `Location.get`. -/
def get (p : Pool) (t : T) : Option LocData := p.get t

/-- `Location.pp_data`. -/
def ppData (d : LocData) : String :=
  let s := s!"{d.file} {d.line1}:{d.col1}"
  let s := if d.line1 == d.line2 && d.col1 != d.col2 then s ++ s!"-{d.col2}" else s
  if d.line1 != d.line2 then s ++ s!"-{d.line2}:{d.col2}" else s

/-- `'a located`. -/
structure Located (α : Type) where
  elt : α
  loc : T

instance {α : Type} [Inhabited α] : Inhabited (Located α) := ⟨{ elt := default, loc := 0 }⟩

end RefinedCFrontend.Location
