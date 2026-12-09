/* config.h for translating against the pinned, unconfigured libxml2 tree
 * (v2.15.4, 96498992). A configured build generates this file from the
 * tree's config.h.cmake.in; the values here declare available what the
 * Cerberus runtime's libc headers provide. The feature switches
 * (LIBXML_*_ENABLED) are in xmlversion.h, which gen-xmlversion.py
 * generates from the tree's template. */
#define HAVE_STDINT_H 1
/* No sys/random.h in the runtime: dict.c seeds from time() instead. */
#define HAVE_DECL_GETENTROPY 0
/* The runtime's posix/glob.h is empty. */
#define HAVE_DECL_GLOB 0
#define HAVE_DECL_MMAP 1
#define HAVE_DLOPEN 1
/* catalog.c builds its default catalog path from this by concatenation. */
#define XML_SYSCONFDIR "/etc"
/* Left undefined: HAVE_SHLLOAD, HAVE_LIBREADLINE, HAVE_LIBHISTORY,
 * HAVE_FUNC_ATTRIBUTE_DESTRUCTOR, XML_THREAD_LOCAL. */
