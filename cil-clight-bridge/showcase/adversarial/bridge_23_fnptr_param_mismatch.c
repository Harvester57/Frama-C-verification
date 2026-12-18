/* Adversarial Bridge-23: Function-pointer parameter signedness mismatch
   between Frama-C (`int32_t (*)(int32_t)`) and CompCert (`int32_t (*)(uint32_t)`).
   Both target functions are identical in CIL and Clight; only `call_via_fp`'s
   function-pointer parameter type diverges.
   Expected gate: bridge_gate, diagnostic: TypeOrSignednessMismatch. */
#include <stdint.h>

static int32_t callee_s(int32_t x) {
  return x + 1;
}

static int32_t callee_u(uint32_t x) {
  return (int32_t)(x + 1u);
}

static int32_t call_via_fp(
#ifdef __COMPCERT__
    int32_t (*fp)(uint32_t)
#else
    int32_t (*fp)(int32_t)
#endif
) {
#ifdef __COMPCERT__
  return fp(41u);
#else
  return fp(41);
#endif
}

int main(void) {
  int32_t keep_s = callee_s(1);
  int32_t keep_u = callee_u(1u);
#ifdef __COMPCERT__
  int32_t r = call_via_fp(&callee_u);
#else
  int32_t r = call_via_fp(&callee_s);
#endif
  if (r == 42 && keep_s == 2 && keep_u == 2) {
    return 0;
  }
  return 1;
}
