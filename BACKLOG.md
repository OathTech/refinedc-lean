# Backlog

High-value work to come back to. This is not a list of everything open: release
blockers and known limits are in `docs/PUBLIC-ALPHA.md`, and findings belong in
the place that fixes them. An item earns a line here when it is worth real effort,
is not being done now, and would otherwise be forgotten. Keep it to about ten
items; when one is added, ask which one leaves. Remove an item when it is done or
no longer wanted.

Each item says what, why it matters, and what would make it the next thing to do.

1. **A Cerberus-aligned model.** Caesium stays upstream's Caesium with two changes
   (A1, the signed-remainder side condition, and B1, a result for the right
   shift of a negative operand); the default mode refuses programs where that model differs from C
   (evaluation order, block-scoped lifetimes, `const`, `_Noreturn`), and does not
   detect an address escaping through a call or a struct, or `const` laundered
   through an integer. A new, explicitly separate model that follows Cerberus
   turns those refusals into proofs. Start: `docs/dev/CERBERUS-ALIGNMENT-CHARTER.md`;
   its instrument is the driver differential (`scripts/upstream/check-differential.sh`).
   Next when the pre-alpha is out.

2. **Redesign of the proof-search engine.** `RefinedC/Search` is frozen apart from
   narrow fixes. The 38 open upstream proofs, the heartbeat budgets and most
   usability complaints about stuck proofs lead back to it. Next when there is a
   design the owner has agreed.

3. **A claimed kernel check for a package that takes the library by path.**
   `lake check`'s sandbox sees only the package directory, so the packages under
   `examples/` (and any project built against a local checkout) can run it only unsandboxed,
   which claims nothing. Routes: a git requirement at a pinned revision, or
   importing the generated modules from the root package. Decided 2026-12-01
   [USER] to leave it for the pre-alpha. Next when a case study outside the root
   package is to be presented as verified.

4. **The libxml2 executable contract.** A contract a client can use, with the
   library's functions proved against it, is being built on
   `libxml2/executable-contract`, a long-running integration branch of the
   development history (not published) that its own worker keeps rebased on `main`; it replaces the present `examples/libxml2` and
   is not ready for the alpha; the earlier branch `wip/libxml2-return-accounting`
   is kept as a possible source of proofs. Next when the owner says the branch is ready to land.

5. **Show what a built theorem assumed.** The translator lists assumed contracts
   per source, but a built theorem is not linked to the contracts its proof relied
   on, so a reader cannot tell from the listing what a theorem rests on.
   Next before anyone outside the project relies on the listing.

6. **The open upstream proofs.** `RefinedCExamples/PROOFS.tsv` gives each of
   upstream's theorems its route and `scripts/reports/corpus-open-stops.tsv` says
   where each open one stops. A Lean counterpart of an upstream tactic is added
   only when measured against that table. Next in batches, by stop class.

7. **The remaining exceptions.** `CLAUDE.md` lists the suppressed checks that
   stand. The largest family is the name check on upstream names containing `__`
   (generated struct tags); a naming rule for generated tags would remove most of
   it. Next when the printer's naming is touched for another reason.

8. **The rebuild on macOS between workspaces that take the library by path.**
   On macOS the library is compiled again, one to three minutes, when the build
   moves from one workspace that requires it by path to another; on Linux it is
   not. The cause is not established
   (`docs/dev/history/REHEARSAL-2026-12-09-MACOS.md`). The record's suggested
   reproduction: two small workspaces and one path dependency on a package with a
   native library. Its result decides whether a report goes to Lake or to
   iris-lean. Next when a second macOS user reports the cost, or before path
   requirements are recommended for real projects.

9. **The rest of the fact-check's work list.** `docs/dev/UPSTREAM-FACT-CHECK.md`
   ("Work list") says which of its items are done; the rest are wording in
   comments and development records that an upstream author would read as
   wrong or unfair. Next before the first release after the pre-alpha.
