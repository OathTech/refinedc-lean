# libxml2 case study: a client contract

**Goal.** A specification of libxml2 that client code can use, in service of
verifying software that calls the library. The first step is one small client proved against an assumed library
contract; real library bodies are then proved against that same contract,
starting with the element accessors. Coverage of library internals, parity
with the earlier Coq proofs and function counts are not goals.

**Where it stands.** One small caller of libxml2, `count_items`, is verified
against a contract for five library functions, and the bodies of three of
those functions, in the real `tree.c`, are verified against the same contract.
The other two contracts are assumed.

| File | Role |
|---|---|
| `client/libxml2_contract.h` | The contract: annotated redeclarations of prototypes from the real `parser.h` and `tree.h` |
| `proofs/client/count_items/xml_contract.lean` | The document model, the specified inputs (`InSpec`) and the assumed resources (`XmlLib`, `XmlGlobals`) |
| `client/count_items.c` | The client and its loop invariant |
| `xml_facts.lean`, `xml_rules.lean` beside it | Consequences of the model, and one typing rule for node handles; proved |
| `client/control_*.c` | Negative controls: a use after `xmlFreeDoc` and an off-by-one claim. Both must be rejected |
| `tree/tree_accessors.c` | The library-side translation unit: it includes the real, unmodified `tree.c` of the pinned libxml2 and names the 65 function bodies that are not translated |
| `proofs/tree/tree_accessors/doc_repr.lean` | Document ownership defined over the real structs, with its rules and lemmas; proved |
| `accessor_proofs.lean` beside it | The three body proofs, with their loop invariants |
| `Theorems.lean` | The theorem joining the client to the proved bodies; the package's default target |

The hand-written Lean files are side files of the C sources, so they sit where
the translator prints the generated modules (`proofs/<source path>/`). The
generated modules themselves (`generated_*.lean`) are not checked in.

## What is established

All by the kernel, with the standard axioms only.

- `type_count_items`: for every instance of the assumed resources, if the
  five library functions meet the contract, `count_items` is well typed
  (`typed_function`) at its contract: on a specified input denoting the
  element `t` it returns -1 or the number of children of `t`. Well-typedness
  is what the verifier's adequacy theorem turns into absence of undefined
  behaviour; that theorem is not instantiated for this program here.
- `type_xmlDocGetRootElement`, `type_xmlFirstElementChild`,
  `type_xmlNextElementSibling`: the bodies in the real `tree.c` meet the
  contract, for the
  instance `xmlLibC` in which owning a document is defined over the real
  `xmlDoc` struct and the common part of every node struct.
- `Libxml2Case.count_items_with_proved_accessors`: for that instance,
  `count_items` needs contracts assumed only for `xmlReadMemory` and
  `xmlFreeDoc`.

## What is assumed

- `xmlReadMemory` and `xmlFreeDoc`. The first is the parser and stays
  assumed; the frontend refuses the second's body.
- That `xmlReadMemory` builds, for a specified input, the tree the input
  denotes, and never more elements than the input has bytes. Specified, not
  proved and not yet tested against the real library.
- The "library ready" resource (`XmlGlobals`), opaque.
- With document ownership defined (`xmlLibC`), the contract of
  `xmlReadMemory` also assumes that the memory of any document it returns
  has the shape that definition describes: an `xmlDoc`, and for every node
  the common fields with `type`, `children` and `next` as the model says.
  Entity-reference nodes are covered (`Node.link`). Whether the parser can
  build anything the model cannot describe has been checked only by reading
  `tree.c` and `parser.c`.
- The configuration stated at the top of `libxml2_contract.h`.

The specified inputs are a deliberately tiny language: one element of nested
tags with ASCII names and nothing else, at most 100 deep. For any other
input the contract promises only that a returned document can be traversed
and freed safely.

## How the bodies are proved

The body proofs are hand-driven runs of the automation: the loop invariants
are in the Lean proof, not in the C source, and each proof steps in to borrow
a node from the document and to give it back. They name some hypotheses the
automation generated and the block labels the translation gave the loops and
`switch` joins, so a change to either naming breaks them.

A node is owned as the fields every libxml2 node struct begins with
(`nodeHead`), not as a whole `struct _xmlNode`, because the node structs have
different sizes. The real code reads those fields through an `xmlNode *`;
`typed_place_head_eq` justifies that from the field offsets.

## Limits

- The contract of `xmlFreeDoc` cannot be proved for the present definition
  of document ownership, even if the frontend accepted the body. The
  definition owns the `xmlDoc` struct and the common part of each node, which
  is what the accessors need. Freeing needs the whole of each node, the
  strings, attributes, namespaces and dictionary, and the allocator's
  permission. Proving `xmlFreeDoc` means enlarging the definition, and the
  accessor proofs would then have to be redone against it.
- Node names are in the model but not tied to memory: the ownership
  definition leaves the `name` field arbitrary, so "the tree the input
  denotes" constrains memory in shape and kinds only. `last`, `parent`,
  `prev` and `doc` are unconstrained too.
- The client contract does not require the document to be freed, and a
  client that always returned -1 would satisfy it. There is no negative
  control for either.
- Reading a node's common fields through an `xmlNode *` is justified in
  Caesium, where member access is an offset. C's effective-type rules are
  not modelled.
- The library-side unit defines 171 functions: the 168 of `tree.c` and three
  static inline helpers from its private headers. 3 are proved, 103 are
  translated with no contract and no theorem, and 65 are not translated
  because their bodies use constructs the frontend refuses (64 with no
  contract, and `xmlFreeDoc`, whose contract is assumed; five of the 64 cast
  `const` away, which the default translation refuses). The 65 are named
  one by one in `tree/tree_accessors.c`; nothing is skipped implicitly. The
  coverage table calls the three proved ones `manual-proof`.
- The client's precondition `bytes.length ≤ max_int i32` repeats what the
  type of `len` already implies; the automation does not recover that fact
  from a variable that is only passed on.
- Nothing here is covered by the repository's trust check (`scripts/check.sh`).

## Check

The package is an ordinary Lake package whose one requirement is the
translator's package of the surrounding checkout. It needs the pinned libxml2
tree at `deps/libxml2` of the repository: a clean clone of libxml2 at tag
`v2.15.4` (commit `96498992efa48d52b0e8b83058bd88dbdaf153c1`), which this
repository does not carry (`deps/` is ignored). `rc-project.toml` names the
include directories and macros, so the commands carry no options. From this
directory:

```sh
python3 gen-xmlversion.py ../../deps/libxml2 .gen/libxml/xmlversion.h
lake exe refinedc-frontend client/count_items.c client/control_use_after_free.c client/control_wrong_result.c tree/tree_accessors.c
lake build
lake check
```

The translator's listing says, for each function of `tree.c`, whether a
theorem is stated for it, its contract is assumed, it is translated without a
theorem or it is not translated. The two controls are translated like the
client; their proof modules must not build, and no target imports them:
`lake build proofs.client.control_wrong_result.generated_proof_count_items_wrong`
is a Lean error. `check.sh` runs these steps for the repository's developers
and checks that the tree is the pinned commit, unmodified.

Whether the theorems stand is Lake's statement, not the script's: the script
ends with `lake build --wfail` and `lake check` in this package. The default
target is `Theorems.lean`, which imports the four proof modules, so `lake
check` replays them and everything they import through the kernel and rejects
any axiom other than `propext`, `Classical.choice` and `Quot.sound`.

Not covered: the two control modules (they must not build, so no target
imports them), the translation itself (which C program the modules are
about is the frontend's statement), and the other 103 translated functions,
which have no theorem.

`lake check` starts its own sandbox, on Linux only. That run has not been
made for this package: Lake's sandbox hides home directories and puts back
only the package's own directory, and this package takes the library from the
surrounding checkout by path, so the sandboxed run cannot find it
([setup guide](../../docs/SETUP.md#what-lake-check-says)). `lake check
--inadvisably-no-sandbox` (`check.sh --no-sandbox`) replays through the kernel
without the sandbox, and the script's last line then says `NOT CLAIMED`. A
claimed result needs the package to take the library by git at a fixed
revision; `BACKLOG.md` tracks it.
