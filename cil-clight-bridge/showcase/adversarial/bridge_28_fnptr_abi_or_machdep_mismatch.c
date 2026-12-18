/* Adversarial Bridge-28: Indirect function-pointer call arity / ABI mismatch
   between Frama-C (`int32_t (*)(int32_t)`) and CompCert
   (`int32_t (*)(int32_t, int32_t)`).
   Expected gate: bridge_gate, diagnostic: TypeOrSignednessMismatch. */
#include <stdint.h>

static int32_t unary_op(int32_t x) {
  return x + 1;
}

static int32_t binary_op(int32_t x, int32_t y) {
  return x + y;
}

static int32_t invoke_abi(
#ifdef __COMPCERT__
    int32_t (*fp)(int32_t, int32_t),
#else
    int32_t (*fp)(int32_t),
#endif
    int32_t a,
    int32_t b
) {
#ifdef __COMPCERT__
  return fp(a, b);
#else
  (void)b;
  return fp(a);
#endif
}

int main(void) {
  int32_t keep_u = unary_op(1);
  int32_t keep_b = binary_op(1, 2);
#ifdef __COMPCERT__
  int32_t r = invoke_abi(&binary_op, 20, 22);
#else
  int32_t r = invoke_abi(&unary_op, 41, 0);
#endif
  if (r == 42 && keep_u == 2 && keep_b == 3) {
    return 0;
  }
  return 1;
}
