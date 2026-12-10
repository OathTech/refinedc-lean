# Downstream handoff

This record identifies the original authenticated handoff, made while the
repository was private; it is public since 2026-12-10. For a new installation
use the [setup guide](../SETUP.md). The [alpha punch list](../PUBLIC-ALPHA.md) records
the choice of a public destination and the anonymous installation rehearsal.

The remote, then private, is `git@github.com:OathTech/refinedc-lean.git`. The published
extraction baseline is `44881224b37c20296126f2857d4d7d798708b993` on
`extract/initial-port`. The earlier Coq verification of libxml2 was kept
apart from the Lean baseline, never merged into it, and is not part of this
repository.
The [extraction report](history/EXTRACTION-VALIDATION.md) records the independent validation.
Further publication requires explicit approval of the destination and refs.

1. Clone the remote into a fresh sibling directory and verify
   the exact published commit. Follow SETUP.md using that checkout's own sources,
   opam switch, dependency clones and build outputs. Run `lake check` (`scripts/check.sh`),
   `scripts/report.sh`, and a newly initialized external consumer. Confirm the
   consumer's manifest uses the private URL and exact commit, then check a small
   annotated C function, ending with `lake check` in the consumer. Exercise a deliberate
   refusal too. Authentication and actual remote acquisition are tested here.
2. Continue development in that repository. Keep the archive's remediation work
   separate until individual results satisfy its documented promotion criteria.

The downstream cutover landed in `cerberus-caesium`, which is not published, at `92969f694`.
Its `scripts/refinedc-pin.env` pins this repository by URL and commit for
the machine and source proofs. Driver simulation and certification are
developed and tested downstream. Standalone setup, verification and release
use this checkout and its own declared dependencies.
