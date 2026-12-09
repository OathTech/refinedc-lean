/*
 * buf.c: memory buffers for libxml2
 *
 * new buffer structures and entry points to simplify the maintenance
 * of libxml2 and ensure we keep good control over memory allocations
 * and stay 64 bits clean.
 * The new entry point use the xmlBuf opaque structure and
 * xmlBuf...() counterparts to the old xmlBuf...() functions
 *
 * See Copyright for the status of this software.
 *
 * Author: Daniel Veillard
 */

/* libxml2 v2.15.4 licence (deps/libxml2/Copyright):
Except where otherwise noted in the source code (e.g. the files dict.c and
list.c, which are covered by a similar licence but with different Copyright
notices) all the files are:

 Copyright (C) 1998-2012 Daniel Veillard.  All Rights Reserved.
 Copyright (C) The Libxml2 Contributors.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is fur-
nished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FIT-
NESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT.  IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.

*/

/* Native xmlBufShrink from libxml2 v2.15.4, 96498992, unmodified. Whole buf.c
   is refused by the frontend. The other buffer functions, and the parts of
   the buffer model they used, were attempted earlier and removed; they are
   not part of this repository. */
#include <stddef.h>
#include <stdint.h>
#include <limits.h>
/* Preserve the native unused-parameter markings for ordinary C compilers.
   RefinedC does not need those nonsemantic compiler attributes. */
#if defined(__GNUC__) && !defined(__refinedc__)
#define ATTRIBUTE_UNUSED __attribute__((unused))
#else
#define ATTRIBUTE_UNUSED
#endif
typedef unsigned char xmlChar;
typedef struct _xmlBuf xmlBuf;
typedef xmlBuf *xmlBufPtr;
#define BUF_FLAG_OOM (1u << 0)
#define BUF_FLAG_OVERFLOW (1u << 1)
#define BUF_FLAG_STATIC (1u << 2)
#define BUF_ERROR(buf) ((buf)->flags & (BUF_FLAG_OOM | BUF_FLAG_OVERFLOW))
#define BUF_STATIC(buf) ((buf)->flags & BUF_FLAG_STATIC)
struct _xmlBuf {
    xmlChar *content;
    xmlChar *mem;
    size_t use;
    size_t size;
    size_t maxSize;
    unsigned flags;
};


//@rc::import buffer_storage from RefinedCExamples.libxml2.surface.buffer_core
//@rc::import buffer_model from RefinedCExamples.libxml2.surface.buffer_core
//@rc::import buffer_ops_model from RefinedCExamples.libxml2.surface.buffer_core (for proofs only)
//@rc::import buffer_ops_rules from RefinedCExamples.libxml2.surface.buffer_core (for proofs only)
//@rc::import buffer_ops_tactics from RefinedCExamples.libxml2.surface.buffer_core (for proofs only)
//@rc::import buffer_rules from RefinedCExamples.libxml2.surface.buffer_core (for proofs only)
//@rc::context [MallocG GF]

[[rc::parameters("p : {Option loc}", "s : bcView", "n : Int")]]
[[rc::args("p @ optionalO<λ l. l @ &own<bcBuffer<s>>, null>", "n @ int<size_t>")]]
[[rc::returns("{bcShrinkCount p s n} @ int<size_t>")]]
[[rc::ensures("[optionalOwned p (bcBuffer (bcShrinkView p s n))]")]]
[[rc::tactics("liAllGoals bc_shrink_tail")]]
size_t
xmlBufShrink(xmlBuf *buf, size_t len) {
    if ((buf == NULL) || (BUF_ERROR(buf)))
        return(0);
    if (len == 0)
        return(0);

    if (len > buf->use)
        return(0);

    buf->use -= len;
    buf->content += len;
    buf->size -= len;

    return(len);
}
