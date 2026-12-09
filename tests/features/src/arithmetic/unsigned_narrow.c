/* unsigned narrow.
 * Contract: Returns exactly 1.
 * Reference: pinned RefinedC tutorial/t01_basic.c.
 */
[[rc::returns("{1} @ int<u8>")]]
unsigned char unsigned_narrow(void) { return (unsigned char)257; }
