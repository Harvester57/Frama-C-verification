/* Benchmark 14 (memaddr/memory): Struct field update with framing on untouched field. */
#include <stdint.h>

struct Pair {
  int32_t x;
  int32_t y;
};

/*@
  requires \valid(p);
  requires -100000 <= p->x <= 100000;
  requires -100000 <= delta <= 100000;
  terminates \true;
  assigns p->x;
  ensures p->x == \old(p->x) + delta;
  ensures p->y == \old(p->y);
*/
void struct_field_frame(struct Pair *p, int32_t delta) {
  p->x = p->x + delta;
}
