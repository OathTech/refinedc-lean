/* The translation unit of the library side: the real tree.c of the pinned
 * libxml2 (v2.15.4, 96498992), included unmodified. The contracts come from
 * libxml2_contract.h. Nothing in tree.c is annotated or edited.
 *
 * Proved here: xmlDocGetRootElement, xmlFirstElementChild and
 * xmlNextElementSibling (body proofs in accessor_proofs.lean, beside the
 * generated modules in proofs/tree/tree_accessors/).
 *
 * Not translated: the 65 functions named below, whose bodies use constructs
 * the frontend refuses. Each is named explicitly; a refused body that is not
 * named fails the translation. xmlFreeDoc is one of them and carries a
 * contract, so it is reported as assumed. The other 103 functions of the
 * unit (100 of tree.c and three static inline helpers from its private
 * headers) are translated and have no contract and no theorem.
 * `refinedc-frontend` prints the full per-function list.
 */
#define IN_LIBXML
#include "libxml.h"
#include "../client/libxml2_contract.h"

//@rc::context [XmlGlobals GF]
//@rc::import xml_facts from proofs.client.count_items
//@rc::import doc_repr from proofs.tree.tree_accessors
//@rc::import accessor_proofs from proofs.tree.tree_accessors (for proofs only)

[[rc::manual_proof("proofs.tree.tree_accessors:accessor_proofs, type_xmlDocGetRootElement_body")]]
xmlNode *xmlDocGetRootElement(const xmlDoc *doc);
[[rc::manual_proof("proofs.tree.tree_accessors:accessor_proofs, type_xmlFirstElementChild_body")]]
xmlNode *xmlFirstElementChild(xmlNode *parent);
[[rc::manual_proof("proofs.tree.tree_accessors:accessor_proofs, type_xmlNextElementSibling_body")]]
xmlNode *xmlNextElementSibling(xmlNode *node);

//@rc::skip_body xmlBuildQName xmlCopyDtd xmlCopyNamespaceList xmlCopyPropInternal xmlCopyPropList
//@rc::skip_body xmlCreateIntSubset xmlDOMWrapAdoptAttr xmlDOMWrapAdoptBranch xmlDOMWrapCloneNode
//@rc::skip_body xmlDOMWrapNSNormAcquireNormalizedNs xmlDOMWrapNSNormDeclareNsForced
//@rc::skip_body xmlDOMWrapReconcileNamespaces xmlDOMWrapRemoveNode xmlFreeDoc xmlFreeDtd
//@rc::skip_body xmlFreeNode xmlFreeNodeList xmlFreeProp xmlGetNodePath xmlGetNsListSafe
//@rc::skip_body xmlGetPropNodeInternal xmlIsXHTML xmlNewCDataBlock xmlNewCharRef xmlNewComment
//@rc::skip_body xmlNewDoc xmlNewDocFragment xmlNewDocPI xmlNewDocProp xmlNewDtd xmlNewElem
//@rc::skip_body xmlNewEntityRef xmlNewPropInternal xmlNewReconciledNs xmlNewReference xmlNewText
//@rc::skip_body xmlNewTextLen xmlNewXmlNs xmlNodeGetBaseSafe xmlNodeGetContent xmlNodeGetLang
//@rc::skip_body xmlNodeGetSpacePreserve xmlNodeListGetStringInternal xmlNodeParseAttValue
//@rc::skip_body xmlNodeSetBase xmlNodeSetLang xmlNodeSetSpacePreserve xmlReconciliateNs
//@rc::skip_body xmlReplaceNode xmlSearchNsByHrefSafe xmlSearchNsByNamespaceStrict
//@rc::skip_body xmlSearchNsByPrefixStrict xmlSearchNsSafe xmlSetNsProp xmlSplitQName2
//@rc::skip_body xmlSplitQName3 xmlSplitQName4 xmlStaticCopyNode xmlStaticCopyNodeList
//@rc::skip_body xmlValidateQName
// These five cast const away from a pointed-to type, which the default translation refuses (it does not model const).
//@rc::skip_body xmlBufGetNodeContent xmlFreeNs xmlGetPropNodeValueInternal xmlNewDocText xmlNodeSetName

#include "tree.c"
