/* The client under study: one small caller of libxml2, proved against the
 * assumed contract in libxml2_contract.h. The XML arrives as an argument
 * because the frontend refuses string literals.
 */
#include "libxml2_contract.h"

//@rc::context [XmlLib GF]

//@rc::import xml_facts from proofs.client.count_items

/* Number of child elements of the document's root, or -1.
 * Claimed for every input: no undefined behaviour.
 * Claimed for a specified input denoting the element t: the result is -1 or
 * the number of children of t. */
[[rc::parameters("p : loc", "beta : OwnState", "bytes : {List Int}")]]
[[rc::args("p @ &frac<beta, array<u8, {bytes at_type (int u8)}>>", "{(bytes.length : Int)} @ int<i32>")]]
[[rc::requires("{(bytes.length : Int) ≤ max_int i32}", "[xml_ready]")]]
[[rc::exists("r : Int")]]
[[rc::returns("r @ int<i32>")]]
[[rc::ensures("{∀ t, InSpec t bytes → r = -1 ∨ r = (t.children.length : Int)}")]]
[[rc::ensures("frac beta p : array<u8, {bytes at_type (int u8)}>", "[xml_ready]")]]
[[rc::lemmas("has_rootElement", "has_elementChildren", "firstElementChild_eq", "nextElementSibling_elementChildren")]]
[[rc::tactics("liAllGoals (try (apply count_done <;> assumption))")]]
[[rc::tactics("liAllGoals (try (have := elementChildren_length_le ‹Doc› (Doc.rootElement ‹Doc›); omega))")]]
int count_items(const char *xml, int len) {
    xmlDocPtr doc = xmlReadMemory(xml, len, NULL, NULL,
                                  XML_PARSE_NOERROR | XML_PARSE_NOWARNING);
    if (doc == NULL) return -1;
    xmlNodePtr root = xmlDocGetRootElement(doc);
    int n = 0;
    [[rc::exists("i : Nat", "d : loc", "m : Doc")]]
    [[rc::inv_vars("doc : d @ &own<m @ xmldoc>", "n : i @ int<i32>",
                   "c : {(m.elementChildren m.rootElement)[i]?} @ optionalO<λ a. a @ &shr<xmlNodeTok<d>>, null>",
                   "xml : p @ &own<place<p>>")]]
    [[rc::constraints("{m.Denotes bytes}", "{m.elementCount ≤ bytes.length}",
                      "{i ≤ (m.elementChildren m.rootElement).length}", "{(bytes.length : Int) ≤ max_int i32}", "[xml_ready]",
                      "[p ◁ₗ{beta} (array (u8) (bytes at_type (int u8)))]")]]
    for (xmlNodePtr c = xmlFirstElementChild(root); c != NULL; c = xmlNextElementSibling(c))
        n++;
    xmlFreeDoc(doc);
    return n;
}
