# Extraction review

An independent review inspected the extracted package boundary, setup, consumer
interface and trust checks. Re-review at `dfbca3d` found the six identified issues
addressed, with no new blocking finding from that inspection.

| Finding | Disposition |
|---|---|
| Generated external consumer proofs lacked fresh replay | The CLI builds one import root for checked proofs, prints their axioms, and runs fresh kernel replay before reporting success. Replay failure is red. The exact temporary-root protocol passed a real capped Init smoke test. |
| Trust gate could use dirty pinned Lean dependencies | `check.sh` now runs the existing dependency verifier before builds. It rejects missing, dirty or mismatched sources. |
| Environment replacement discarded Git credential helpers | Setup and the CLI retain normal Git configuration. No global configuration is modified; an explicitly supplied Git configuration remains respected. Actual private-remote authentication still needs the publication checkout test. |
| `--out` could recursively delete the project | Validation precedes mutations and refuses protected roots/ancestors, source paths, symlinks and nonempty outputs. Mock tests verified source markers survive the refusal cases. |
| Statement reports located donor state through the primary worktree | Each checkout now resolves its own donor and report state. No primary-worktree fallback remains. |
| Default reports had undocumented Coq prerequisites and stale wrappers | Donor comparisons are explicit `--donor` reports with documented inputs and reconstruction limits. Wrappers for excluded packages and the obsolete dependency-override setup are removed. |

The review found no excluded package imports or forbidden proof constructs in
the selected source scan. Static replay-closure inspection covers the core
logic, adequacy and derivation modules. The installed Lake resolver rebases
inherited relative paths through the Git package subdirectory, supporting the
internal package layout. These observations do not replace the full project
build, axiom census, replay or independent consumer test; their actual results
belong in EXTRACTION.md.

Optional historical Coq reconstruction remains incomplete and is not claimed as
validated. The separate archive retains explicit assumptions, source changes,
failed proofs and timeouts. Review of an individual future remediation landing
must assess its own exact statements and reproduced results.

## Findings from integrated execution

The first migrated automation fixture was definitionally equal to the original
but hid its expanded statement behind a helper definition. Three syntax-sensitive
regressions failed. The fixture now preserves the original expanded literal and
byte constructor, all original test assertions are restored, and the full
derivations build passes. Independent source comparison confirmed the repair
without weakened assertions or solver changes.

The initial generated-input report failed to preprocess the retained libxml2
`dict_list_client.c`: its included `pointer_api_append_count.c` had been omitted
with downstream examples. The exact source bytes are now retained at the original
relative path as an included fixture, outside the six-entry example table.
Independent inspection confirmed the include closure stays in this repository;
all 504 generated-input comparisons pass after restoration.
