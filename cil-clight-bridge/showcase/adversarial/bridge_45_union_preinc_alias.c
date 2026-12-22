/* Adversarial Bridge-45: Unsequenced pre-increment and write across distinct
   struct types overlapping inside a union (`union U { struct A a; struct B b; }`).
   CompCert C has no strict TBAA, and ISO C99 permits distinct struct members of
   a union to share storage, so `q->b.y = ++(p->a.x)` is an evaluation-order
   write-write/write-read conflict that MUST be rejected fail-closed.
   Expected gate: bridge_gate, diagnostic: EvalOrderSideEffectHazard. */
#include <stdint.h>

struct A {
  int32_t x;
};

struct B {
  int32_t y;
};

union U {
  struct A a;
  struct B b;
};

int main(void) {
  union U u;
  u.a.x = 1;
  union U *p = &u;
  union U *q = &u;
  q->b.y = ++(p->a.x);
  return (q->b.y == 2) ? 0 : 1;
}
