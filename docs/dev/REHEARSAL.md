# First-project rehearsal

The rehearsal asks whether someone new to the project can get from its README
to a checked proof of their own C, and where the documents let them down.

It is run by a person or an agent who has not worked on the project, on their
ordinary development machine, macOS or Linux, with whatever is already
installed there. They have a copy of the repository at the release-candidate
commit, however the owner provides it. Start from `README.md` and follow what
it links, as a user would. If reaching a goal needed something a user would
not have (the internal notes under `docs/dev/`, the tool's source, a question
to the authors), that is a finding: record it.

The repository is public since 2026-12-10. The runs recorded so far were
made before that, when the library could not be fetched from its public
address, so a project of your own required the copy you were given by path, as
the setup guide's section on your own project describes. Everything you run should be a
Lake command; needing a script of the repository is a finding.

## Goals

1. **Install what the setup guide asks for**, before any Lake command, in
   the order the guide gives. Reached when what it names is installed and
   nothing else turned out to be needed, then or later.
2. **Build what the guide says to build.** Reached when the Lake commands it
   gives finish without an error and a C file can be translated.
3. **See what is machine-checked.** Reached when you can say, from the README
   and a run of your own, what Lean's kernel checked, with which axioms, and
   what is trusted without being checked.
4. **Verify a small C function of your own, in a project of your own.**
   Reached when Lake builds its proof against a contract you wrote, and the
   generated specification states that contract.
5. **See a false contract rejected.** Change the contract so that it no longer
   holds. Reached when the build fails and you can tell from Lean's message
   what could not be proved, and where in the C.
6. **Meet a refusal.** Write ordinary C that the tool refuses. Reached when
   the message names the construct, the documents say what your choices are,
   and one of them works.
7. **Use an assumed contract.** Declare a function with a contract and no
   body, and call it. Reached when the caller is proved and you can point to
   where the output says the callee's contract was assumed.
8. **Finish a proof the automation leaves open.** With the guide to writing
   Lean, supply a lemma or a proof for a function whose proof stops. Reached
   when it is proved and you can say what was stuck.
9. **Work through the tree tutorial.** Reached when it ends as the tutorial
   says it should.
10. **Run the kernel check on your own project.** Reached when Lake's check
    accepts the project and you can say what that covers and what it does
    not. With the library taken by path, as in the runs made before
    publication, the form that runs is
    `lake check --inadvisably-no-sandbox`, which Lake itself calls not
    trustworthy: Lake sandboxes `lake check`, which it can do on Linux only
    (on macOS it stops and says so), and the sandbox hides a library taken
    by path, so on Linux too the sandboxed form needs a git requirement.
    That is expected; the goal is that the guide told you so and what you
    can still say about your proofs.

## What to record

For each goal: reached or not, and where you got stuck (the sentence that was
missing, wrong or unclear; the error message that did not help).

Once: the platform (operating system and version, shell, processor
architecture, memory), roughly how long the setup and the first build took,
and the disk space used. Approximate figures are fine. If build output or a
toolchain was already there when you started, say so. If the setup guide
lists a known problem for your system ("Where it has run"), say whether you
met it as described and what you did to go on.

Records of past runs are in [history/](history/), one file per run, named
`REHEARSAL-<date>-<system>.md`.

## After publication

The repository is public since 2026-12-10. On that day an outside reader's
run cloned it and fetched the pinned dependencies on a machine without
credentials; the repetition below is not recorded as done.

Repeat goals 1, 2 and 4 from a clone of the public repository made without
credentials, with the project requiring the library from its public address;
on Linux, also goal 10 with `lake check` in its sandbox. The requirement's
`rev` is the release tag (`v0.0.1`) or a full commit hash of the public
history: commits of the development history are not in the public repository.
