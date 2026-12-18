/* Adversarial Bridge-24: Function-pointer return type width mismatch
   between Frama-C (`int32_t (*)(int32_t)`) and CompCert (`int64_t (*)(int32_t)`).
   Both target functions are identical in CIL and Clight; only `call_ret_fp`'s
   function-pointer parameter return type diverges.
   Expected gate: bridge_gate, diagnostic: TypeOrSignednessMismatch. */
#include <stdint.h>

static int32_t ret_i32(int32_t x) {
  return x + 1;
}

static int64_t ret_i64(int32_t x) {
  return (int64_t)x + 1;
}

static int32_t call_ret_fp(
#ifdef __COMPCERT__
    int64_t (*fp)(int32_t)
#else
    int32_t (*fp)(int32_t)
#endif
) {
#ifdef __COMPCERT__
  return (int32_t)fp(41);
#else
  return fp(41);
#endif
}

int main(void) {
  int32_t keep_32 = ret_i32(1);
  int64_t keep_64 = ret_i64(1);
#ifdef __COMPCERT__
  int32_t r = call_ret_fp(&ret_i64);
#else
  int32_t r = call_ret_fp(&ret_i32);
#endif
  if (r == 42 && keep_32 == 2 && keep_64 == 2) {
    return 0;
  }
  return 1;
}
