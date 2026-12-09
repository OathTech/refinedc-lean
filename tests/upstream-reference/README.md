# Upstream RefinedC's generated Coq for the example sources

These files are what upstream RefinedC's frontend prints for its own example
sources. The frontend comparison (`scripts/upstream/check-frontend.sh`) reads
them to compare this port's translation with upstream's. They are reference
material: never edit them, and regenerate them only when the pinned RefinedC
revision changes.

**Provenance.** Generated on 2026-10-16 by `make generate_all` in a checkout
of RefinedC at commit `2e89846baeaa7f65cbe17e3ae7297a8ed5b4feca`, built in its
own opam switch with its pinned Cerberus
(`f11e6b335a687c1b77539f7e5695607d09dfc3ea`). Upstream runs
`refinedc check <file.c>` per source. Its Cerberus settings are fixed in
upstream's `cerb_wrapper.ml`: no execution, no concurrency, the Hafnium
implementation (unsigned plain `char`), and the host C preprocessor with
Cerberus's runtime headers, plus the flags of upstream's `rc-project.toml`.

**Layout.** `<source directory>/<source base name>/generated_{code,spec,proof_*}.v`,
with the source directory relative to the root of upstream's repository. For
example `examples/binary_search/` here holds the output for upstream's
`examples/binary_search.c`, which upstream writes to
`examples/proofs/binary_search/`. There are 57 sources and 462 files.

To compare a checkout against this reference, see
[upstream reports](../../docs/UPSTREAM-REPORTS.md).

**Licence.** RefinedC is distributed under the BSD 3-clause licence; these
generated files derive from its sources and carry the same terms, with two
exceptions. The files under `linux/` were generated from the sources of
RefinedC's `linux/` folder, which upstream places under the GPL-2.0 (the
kernel's version-2-only text) together with everything written into it, its
generated files included: they are GPL-2.0-only. The files under
`examples/mpool/` were generated from `examples/mpool.c`, which is Apache-2.0
(Copyright 2018 The Hafnium Authors), and are labelled Apache-2.0 as the Lean
modules generated from it are. The generated Coq here is kept only as the
frontend's output for comparison. The licence texts are in `docs/licenses/`, and
[NOTICE.md](../../NOTICE.md) has the table.
