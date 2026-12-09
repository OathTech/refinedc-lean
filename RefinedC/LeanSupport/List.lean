import RefinedC.Lithium

/-!
# Extension: `List.reverse_cons` in the `lithium_rewrite` database

An addition with no upstream counterpart. `import RefinedC` brings it in, so it is on in the default mode;
`import RefinedC.Compat` does not. A C source of a compat project asks for it with

    //@rc::import List from RefinedC.LeanSupport (for proofs only)

and its generated proof modules then import this module. A proof elaborated with it loaded is proved with Lean
support, not as upstream proves it.

What it does: this is not a copied registration from RefinedC's `normalize.v`. Upstream's list normalizer exposes
the reverse of a cons, whereas the Lean counterpart deliberately keeps a variable-tail reverse folded. The existing
rewrite database supplies that equation, leaving the counterpart's reduction policy and the ported registration list
unchanged. Together with the ported append-associativity and singleton-append rules, this closes the tutorial's
reversal identities without source-specific side lemmas.
-/

namespace RefinedC.LeanSupport.List
open RefinedC.Lithium

hint_rewrite _root_.List.reverse_cons : lithium_rewrite

end RefinedC.LeanSupport.List
