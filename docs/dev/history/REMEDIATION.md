# libxml2 migration and remediation

The active Lean libxml2 slice stays with the source-proof corpus. Its historical
25-target result distinguishes 18 donor-route closures, two addition-assisted
closures and five stops. It does not establish coverage of libxml2 as a whole.

The former `libxml2-lean-port` branch is an ancestor of the extraction's parent
baseline, with no unique commits to recover. The scoping branch's unproved
`tree_slice.c` sketch and associated Lean side file are already represented in
the current source tree. They are not recovered proof results.

A ref of its own, not part of this repository, preserved the reviewed archive
of the earlier Coq verification of libxml2 at
`a5cbb6dd5e19ef97c4f5ce67fe62e3dde13861ea` from the original repository's
`archive/libxml2-coq-20261028` branch. The worker branch has the same code but
less qualified buffer-contract text. The census branch's relevant files are also
already in that archive. The migration preserves source, recipes and notices;
large transient logs and old build products are not release artifacts.

The archive is historical and has not been rebuilt here. Its recorded CP68
buffer/dictionary surface has 25 completed function artifacts, of which 14 carry
substantive behavior specifications. It also records 44 blocked targets: 41 with
failure witnesses and three timed nonresults. `xmlBufEnd` uses a guarded modified
copy. Some proofs assume Coq UIP (`Ax.eq_rect_eq`); other contracts depend on
helper, allocator or TLS premises. Generated models and safety-only results must
not be counted as functional verification of unchanged upstream C.

The branch README gives the detailed audit and landing criteria. Remediation
should first reproduce each result against explicit pins, classify trust and
contract strength, and address the failed targets individually. Only reviewed,
reproducible slices should land on the main development branch. The archive is
not included in the default Lean build or trust gate. Diagnostics that compare
against it take an explicit `--donor-tree /path/to/RefinedCLibxml2`; they do not
assume the old repository's Git objects exist in this one.
