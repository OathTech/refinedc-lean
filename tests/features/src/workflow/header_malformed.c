/* Header-defined annotation malformed.
 * Contract: Exercises an annotation-bearing local include; malformed input must remain visible.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#include "header_malformed.h"
CONTRACT
int header_malformed(void) { return 7; }
