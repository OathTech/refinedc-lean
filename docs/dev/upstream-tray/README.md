# Upstream tray: the longer write-ups

One numbered file per finding of [`docs/dev/UPSTREAM-TRAY.md`](../UPSTREAM-TRAY.md) that needs more than a table row.
A finding has two roles [USER 2026-12-09]: it tracks something this project has to manage, and it may become a
report to the upstream project. A file here serves one or both. A draft of a report is the text a person sends,
written for the upstream maintainer; a record (drafts 04 and 05) explains a difference this project keeps and is not
sent, because upstream already knows of the finding or has fixed it; a record says so in its first lines.
The row's last column carries the report status: "known upstream: nothing to report", "to report" or "reported". The
owner sends every report; nothing here is sent by an agent. A file is retired with its row when upstream has the fix.

## The standard for a draft before it is sent

Anything reported upstream must be correct, clearly written and checkable. A draft is ready when all of these hold,
and its "How this was checked" section says when and how each was done:

1. **Reproduced as written.** Its instructions were followed literally on upstream's own tool at the stated commit,
   and every quoted output was compared character for character.
2. **Quotations and line numbers checked** against upstream's source at that commit, and citations of a standard or
   of documentation against the text.
3. **Consequences tested.** A claim about what upstream's tool then does (accepts, refuses, proves) was run, or is
   marked as read and not run.
4. **Any suggested fix built and tried.** The patch is complete, applies to the stated commit, builds, fixes the
   reproducer, and its effect on upstream's own examples is stated.
5. **Tracker and current branch searched.** Upstream's issues and its current `master` were checked on the day of
   sending, so that the report is not of something known or fixed. This needs network access.
6. **Readable without this repository.** A summary first; no names, numbers or history of this project; one plain
   sentence saying who reports and that the port and the report were prepared with an AI system.

Draft 01 passed checks 1 to 4 and 6 on 2026-12-10; check 5 is to be done when it is sent. Drafts 02 and 03 have not
been taken through the list.
