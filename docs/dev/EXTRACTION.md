# Extraction origin and validation

Selected source comes from an earlier repository that is not published,
cerberus-caesium, at `b7c5a1fe3ae148e4f90c036a72b6045a85fde4bf`. The original
repository retains its development history. Origin headers and licences are preserved; historical
references to omitted paths refer to that source revision.

The standalone deliverable is annotated C to Lean source proofs over the aligned
Caesium semantics, the public automation assembly, generic port adequacy and
source-level regression tests. Cerberus simulation, certificate construction,
concrete driver-entry witnesses and the paused application campaign stay in the
original repository. The adequacy statement's declarations were later renamed with the namespaces
[USER 2026-11-26].

The independent checkout and private-remote consumer were validated at the
commits in the [extraction results](history/EXTRACTION-VALIDATION.md). The downstream
repository subsequently adopted this port as a pinned dependency. The
[handoff](history/HANDOFF.md) records the revision and the separate remediation branch.

Use the [setup guide](../SETUP.md) for current installation and the
[public alpha punch list](../PUBLIC-ALPHA.md) for the current release criteria.
