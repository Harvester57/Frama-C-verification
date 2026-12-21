/* Adversarial Bridge-41 (Tier D1): Bitfield signedness mismatch between
   Frama-C (`signed int level : 5`) and CompCert (`unsigned int level : 5`).
   Both composites have identical sizeof (4), alignof (4), width (5), and
   offsets (0, 0); only the bitfield signedness differs.
   Rocq `check_composite_env_bf` MUST reject fail-closed (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: BitfieldUnsupported. */
#include <stdint.h>

struct BfSignDiv {
#ifdef __COMPCERT__
  unsigned int level : 5;
#else
  signed int level : 5;
#endif
  unsigned int tag : 3;
};

static int read_level(const struct BfSignDiv *p) {
  return (int)p->level + (int)p->tag;
}

int main(void) {
  struct BfSignDiv x;
  x.level = 3;
  x.tag = 1U;
  int r = read_level(&x);
  return (r == 4) ? 0 : 1;
}
