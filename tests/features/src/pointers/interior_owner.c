/* Container recovery followed by writes.
 * Contract: Recovers the struct from its second field and observes writes to both fields as 43.
 * Reference: pinned RefinedC examples/container_of.c.
 */
#include <stddef.h>
struct pair { int a; int b; };
[[rc::returns("{43} @ int<i32>")]]
int interior_owner(void) { struct pair t; t.a=1; t.b=2; int *b=&t.b; *b=3; struct pair *p=(struct pair *)((unsigned char *)b - offsetof(struct pair,b)); p->a=4; return t.a*10+t.b; }
