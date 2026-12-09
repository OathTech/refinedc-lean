/* Header-defined annotation valid.
 * Contract: Exercises an annotation-bearing local include; malformed input must remain visible.
 * Reference: pinned RefinedC ANNOTATIONS.md.
 */
#include "header_valid.h"
CONTRACT
int header_valid(void) { return 7; }
