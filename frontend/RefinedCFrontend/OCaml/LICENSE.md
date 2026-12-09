# Licences of the files in this directory

The modules here reproduce, in Lean, the behaviour of parts of OCaml 4.14.2's
standard library and runtime that RefinedC's frontend relies on for the exact
text and order of its output. Their header comments name the OCaml sources.

| File | OCaml source it follows | Licence |
|---|---|---|
| `Format.lean` | `stdlib/format.ml`, transcribed function by function under the names of the original | LGPL-2.1 with the OCaml linking exception |
| `Hashtbl.lean` | `stdlib/hashtbl.ml` and the hash of `runtime/hash.c`, transcribed for the iteration order | LGPL-2.1 with the OCaml linking exception |
| `Escape.lean` | None transcribed: it implements the documented behaviour of `String.escaped` (`Bytes.escaped`) and of the `%S` and `%i` conversions in its own way | BSD-3-Clause, the repository's licence |

`format.ml` (by Pierre Weis), `hashtbl.ml` and `hash.c` (by Xavier Leroy, both of
projet Cristal, INRIA Rocquencourt, as the files say) carry the header "Copyright 1996 Institut
National de Recherche en Informatique et en Automatique", distributed "under the
terms of the GNU Lesser General Public License version 2.1, with the special
exception on linking described in the file LICENSE". That file is copied
unchanged in
[docs/licenses/OCaml-LICENSE.txt](../../../docs/licenses/OCaml-LICENSE.txt).
`Format.lean` and `Hashtbl.lean` are distributed under the same terms, and
each says so in its header comment [USER 2026-12-02].

These files are part of the frontend tool. The `RefinedC` library does not
import them.

See also [NOTICE.md](../../../NOTICE.md).
