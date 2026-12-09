# Upstream tray — the filing drafts

One numbered file per finding that is to be reported upstream (RefinedC, Cerberus through cerberus-lean, Lean 4, iris-lean): the text the user
files, written so that the upstream maintainer can read it without this repository — the input, what the tool does,
what the standard or the tool's own documentation says it should do, where in the upstream source the cause is, and a
patch if we have one. The index is the table in `docs/dev/UPSTREAM-TRAY.md` (one row per finding, its status edited in
place); a row that is unambiguously a bug gets a draft here, named in its witness column. The user files every
draft; nothing here is sent by an agent. A draft is retired with its row when upstream has the fix. (`[USER
2026-10-27]`: the tray keeps the filings themselves, as lem-lean's `doc/upstream-tray` does.)
