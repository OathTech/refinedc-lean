#ifndef LIBXML2_CONTRACT_H
#define LIBXML2_CONTRACT_H
/* The assumed libxml2 client contract: annotated redeclarations of prototypes
 * from the real <libxml/parser.h> and <libxml/tree.h> of libxml2 v2.15.4
 * (96498992). The model and the assumed resources are in xml_contract.lean.
 * A file that includes this header says where the resources come from: a
 * client assumes them all (//@rc::context [XmlLib GF]); the library side
 * defines document ownership over the real structs (doc_repr.lean, a side
 * file of tree/tree_accessors.c).
 *
 * Review status: the shape of the contract (three kinds of input, a tiny
 * specified language, opaque node handles) was agreed with the owner on
 * 2026-11-24. The text has not had a line-by-line owner review.
 *
 * Status of each function (the README has the full account):
 *   xmlReadMemory            ASSUMED, permanently (the parser).
 *   xmlFreeDoc               ASSUMED (the frontend refuses its body).
 *   xmlDocGetRootElement     body in the real tree.c PROVED (tree/).
 *   xmlFirstElementChild     body in the real tree.c PROVED (tree/).
 *   xmlNextElementSibling    body in the real tree.c PROVED (tree/).
 * A client that includes this header assumes all five; Theorems.lean joins
 * a client theorem to the three proofs.
 *
 * Narrower than the library: a document argument must be non-NULL (the real
 * functions also accept NULL), and xmlReadMemory is specified only for a NULL
 * URL, a NULL encoding and the options XML_PARSE_NOERROR | XML_PARSE_NOWARNING.
 *
 * Configuration: the headers are read as a conforming compiler that is not
 * GNU C or clang reads them (__GNUC__ and __clang__ undefined, so
 * xmlexports.h supplies no attributes and compiler-specific code takes its
 * generic branch), with the feature set of gen-xmlversion.py and
 * config/config.h (no threads). Plain char is unsigned (the frontend
 * preprocesses with -funsigned-char and translates char that way). The
 * frontend also defines __refinedc__, __cerb__, DEBUG, MAX_CPUS, MAX_VMS and
 * HEAP_PAGES, and check.sh defines HAVE_CONFIG_H and __inline=inline; the
 * libxml2 sources read here do not test the first six. The contract is for
 * that configuration.
 */
#include <libxml/parser.h>
#include <libxml/tree.h>

//@rc::import xml_contract from proofs.client.count_items
//@rc::import xml_rules from proofs.client.count_items

/* Three kinds of input, two promises.
 *   Specified input (InSpec: one element of nested tags, nothing else): a
 *     non-NULL result owns a document that is exactly the tree the input
 *     denotes.
 *   Any other input, well-formed XML or not: a non-NULL result owns some
 *     document. Nothing is said about its content, only that it can be
 *     traversed and freed safely.
 * In every case NULL is possible and says nothing (it also covers
 * allocation failure), and a document has at most as many elements as the input has bytes. */
[[rc::parameters("p : loc", "beta : OwnState", "bytes : {List Int}")]]
[[rc::args("p @ &frac<beta, array<u8, {bytes at_type (int u8)}>>", "{(bytes.length : Int)} @ int<i32>",
           "null", "null", "{parseOptions} @ int<i32>")]]
[[rc::requires("[xml_ready]")]]
[[rc::exists("o : {Option Doc}")]]
[[rc::returns("o @ optionalO<λ m. &own<m @ xmldoc>, null>")]]
[[rc::ensures("{∀ m, o = some m → m.Denotes bytes ∧ m.elementCount ≤ bytes.length}")]]
[[rc::ensures("frac beta p : array<u8, {bytes at_type (int u8)}>", "[xml_ready]")]]
xmlDoc *xmlReadMemory(const char *buffer, int size, const char *URL,
                      const char *encoding, int options);

/* Consumes the document. Node handles stay comparable with NULL, but no
 * accessor can be called with them afterwards. */
[[rc::parameters("d : loc", "m : Doc")]]
[[rc::args("d @ &own<m @ xmldoc>")]]
[[rc::requires("[xml_ready]")]]
[[rc::ensures("[xml_ready]")]]
void xmlFreeDoc(xmlDoc *cur);

[[rc::parameters("d : loc", "m : Doc")]]
[[rc::args("d @ &own<m @ xmldoc>")]]
[[rc::returns("{m.rootElement} @ optionalO<λ a. a @ &shr<xmlNodeTok<d>>, null>")]]
[[rc::ensures("own d : m @ xmldoc")]]
xmlNode *xmlDocGetRootElement(const xmlDoc *doc);

[[rc::parameters("d : loc", "m : Doc", "o : {Option loc}")]]
[[rc::args("o @ optionalO<λ a. a @ &shr<xmlNodeTok<d>>, null>")]]
[[rc::requires("own d : m @ xmldoc", "{m.Has o}")]]
[[rc::returns("{m.firstElementChild o} @ optionalO<λ a. a @ &shr<xmlNodeTok<d>>, null>")]]
[[rc::ensures("own d : m @ xmldoc")]]
xmlNode *xmlFirstElementChild(xmlNode *parent);

[[rc::parameters("d : loc", "m : Doc", "o : {Option loc}")]]
[[rc::args("o @ optionalO<λ a. a @ &shr<xmlNodeTok<d>>, null>")]]
[[rc::requires("own d : m @ xmldoc", "{m.Has o}")]]
[[rc::returns("{m.nextElementSibling o} @ optionalO<λ a. a @ &shr<xmlNodeTok<d>>, null>")]]
[[rc::ensures("own d : m @ xmldoc")]]
xmlNode *xmlNextElementSibling(xmlNode *node);

#endif
