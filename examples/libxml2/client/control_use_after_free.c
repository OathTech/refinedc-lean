/* NEGATIVE CONTROL: must NOT verify. A node handle is used after the document
 * it belongs to has been freed. The check expects the proof to stop.
 */
#include "libxml2_contract.h"

//@rc::context [XmlLib GF]

[[rc::parameters("p : loc", "beta : OwnState", "bytes : {List Int}")]]
[[rc::args("p @ &frac<beta, array<u8, {bytes at_type (int u8)}>>", "{(bytes.length : Int)} @ int<i32>")]]
[[rc::requires("[xml_ready]")]]
[[rc::exists("r : Int")]]
[[rc::returns("r @ int<i32>")]]
int use_after_free(const char *xml, int len) {
    xmlDocPtr doc = xmlReadMemory(xml, len, NULL, NULL,
                                  XML_PARSE_NOERROR | XML_PARSE_NOWARNING);
    if (doc == NULL) return -1;
    xmlNodePtr root = xmlDocGetRootElement(doc);
    xmlFreeDoc(doc);
    xmlNodePtr c = xmlFirstElementChild(root);
    return c != NULL;
}
