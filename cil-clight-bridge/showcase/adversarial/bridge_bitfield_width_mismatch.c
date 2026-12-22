/* Adversarial Bridge-40 (Tier D1): 1-bit bitfield width mismatch between
   Frama-C (`flags : 3; mode : 5`) and CompCert (`flags : 4; mode : 4`).
   Both composites have identical sizeof (4), alignof (4), storage unit
   (I32 Unsigned), and byte offset (0); only the 1-bit width differs.
   Rocq `check_composite_env_bf` MUST reject fail-closed (0 binary emitted).
   Expected gate: bridge_gate, diagnostic: BitfieldUnsupported. */
#include <stdint.h>

struct BfWidthDiv {
#ifdef __COMPCERT__
  unsigned int flags : 4;
  unsigned int mode : 4;
#else
  unsigned int flags : 3;
  unsigned int mode : 5;
#endif
};

static unsigned int read_flags(const struct BfWidthDiv *p) {
  return (unsigned int)p->flags + (unsigned int)p->mode;
}

int main(void) {
  struct BfWidthDiv x;
  x.flags = 2U;
  x.mode = 3U;
  unsigned int r = read_flags(&x);
  return (r == 5U) ? 0 : 1;
}
