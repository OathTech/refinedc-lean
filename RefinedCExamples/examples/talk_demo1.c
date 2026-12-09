/* Copied from upstream's examples/talk_demo1.c (RefinedC 2e89846b, BSD: docs/licenses/RefinedC-BSD.txt) for the Lean
   back-end's spec and proof files: the text is upstream's. The C and the annotation grammar are unchanged.
   */
#include <stddef.h>
#include <refinedc.h>
#include <refinedc_malloc.h>

typedef struct
list_node {
  int val;
  struct list_node *next;
} *list_t;

void append(list_t *l, list_t k) {
  if(*l == NULL) {
    *l = k;
  } else {
    append(&(*l)->next, k);
  }
}

void test() {
  struct list_node * node1 = xmalloc(sizeof(struct list_node));
  node1->val = 1; node1->next = NULL;
  struct list_node * node2 = xmalloc(sizeof(struct list_node));
  node2->val = 2; node2->next = NULL;
  append(&node1, node2);
  if(node1 != NULL) {
    assert(node1->val == 1);
  }
}
