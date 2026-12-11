/* Adversarial UB-10: Doubly-linked list dereference through NULL pxNext link.
   Tests fail-closed rejection when circular list invariants are violated.
   Expected gate: ub_and_spec_gate (no binary produced). */
#include <stdint.h>

struct BadListItem {
  uint32_t value;
  struct BadListItem *next;
  struct BadListItem *prev;
};

static uint32_t bad_unlink(struct BadListItem *item) {
  item->next->prev = item->prev;
  return item->value;
}

int main(void) {
  struct BadListItem n;
  n.value = 42U;
  n.next = (struct BadListItem *)0;
  n.prev = &n;
  return (int)bad_unlink(&n);
}
