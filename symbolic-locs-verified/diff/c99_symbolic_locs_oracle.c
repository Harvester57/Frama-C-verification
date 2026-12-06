/* C99 oracle for SymbolicLocs_core.
 *
 * Ground truth for the concrete semantics the verified model relies on.
 * Built four ways by run_diff.sh (gcc and clang, -O2 and -O0, -std=c99
 * -Wall -Wextra -Werror), plus an ASan/UBSan build; the four outputs must
 * be byte-identical.  Every line is replayed by diff_probe.ml against the
 * extracted Symbolic_locs_core_rocq:
 *
 *   W v bits signed r        integer conversion to a width / bit-field
 *   B op a b bits signed r   binary operation (op: add sub mul and or xor
 *                            div mod lt le gt ge eq ne)
 *   U op a bits signed r     unary operation (op: neg not lnot)
 *   F hi lo is_double        IEEE-754 bit pattern (two 32-bit halves)
 *   Q name r                 IEEE-754 comparison fact
 *   S id ...                 memory scenario over symbolic locations:
 *                              init c0 c1 c2 c3 t0 t1
 *                              pset k j   (p_k = &cell_j)
 *                              w k v      (*p_k = v)
 *                              cw j v     (cell_j = v)
 *                              r k v      (v = *p_k, observed)
 *                              end
 *
 * No undefined behaviour: signed arithmetic is done on unsigned types and
 * converted back, shifts are in range, divisions avoid 0 and INT_MIN / -1.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t rng_state = UINT64_C(0x9e3779b97f4a7c15);

static uint64_t rng_next(void) {
  uint64_t x = rng_state;
  x ^= x >> 12;
  x ^= x << 25;
  x ^= x >> 27;
  rng_state = x;
  return x * UINT64_C(0x2545F4914F6CDD1D);
}

static uint32_t rng_u32(void) { return (uint32_t)(rng_next() >> 32); }

static int rng_range(int lo, int hi) {
  return lo + (int)(rng_u32() % (uint32_t)(hi - lo + 1));
}

/* A value with interesting corner cases. */
static int32_t rng_i32(void) {
  static const int32_t corners[] = {0,          1,          -1,        2,         -2,
                                    7,          8,          15,        16,        127,
                                    128,        255,        256,       32767,     32768,
                                    65535,      65536,      INT32_MAX, INT32_MIN, INT32_MIN + 1,
                                    INT32_MAX - 1};
  uint32_t r = rng_u32();
  if (r % 3u == 0u) {
    return corners[(r / 3u) % (sizeof corners / sizeof corners[0])];
  }
  return (int32_t)rng_u32();
}

struct bf {
  unsigned int u3 : 3;
  signed int s3 : 3;
  unsigned int u5 : 5;
  signed int s5 : 5;
  unsigned int u7 : 7;
  signed int s7 : 7;
};

static void emit_w(int32_t v, int bits, int is_signed, long long r) {
  printf("W %" PRId32 " %d %d %lld\n", v, bits, is_signed, r);
}

static void wrap_section(void) {
  for (int n = 0; n < 400; n++) {
    volatile int32_t v = rng_i32();
    struct bf b;
    memset(&b, 0, sizeof b);
    b.u3 = (unsigned int)v;
    b.s3 = v;
    b.u5 = (unsigned int)v;
    b.s5 = v;
    b.u7 = (unsigned int)v;
    b.s7 = v;
    emit_w(v, 3, 0, (long long)b.u3);
    emit_w(v, 3, 1, (long long)b.s3);
    emit_w(v, 5, 0, (long long)b.u5);
    emit_w(v, 5, 1, (long long)b.s5);
    emit_w(v, 7, 0, (long long)b.u7);
    emit_w(v, 7, 1, (long long)b.s7);
    emit_w(v, 8, 0, (long long)(uint8_t)v);
    emit_w(v, 8, 1, (long long)(int8_t)v);
    emit_w(v, 16, 0, (long long)(uint16_t)v);
    emit_w(v, 16, 1, (long long)(int16_t)v);
    emit_w(v, 32, 0, (long long)(uint32_t)v);
    emit_w(v, 32, 1, (long long)v);
  }
}

static void emit_b(const char *op, long long a, long long b, int is_signed, long long r) {
  printf("B %s %lld %lld 32 %d %lld\n", op, a, b, is_signed, r);
}

static void binop_section(void) {
  for (int n = 0; n < 600; n++) {
    volatile int32_t a = rng_i32();
    volatile int32_t b = rng_i32();
    uint32_t ua = (uint32_t)a;
    uint32_t ub = (uint32_t)b;
    /* Signed: computed on unsigned operands, converted back (wrapping). */
    emit_b("add", a, b, 1, (long long)(int32_t)(ua + ub));
    emit_b("sub", a, b, 1, (long long)(int32_t)(ua - ub));
    emit_b("mul", a, b, 1, (long long)(int32_t)(ua * ub));
    emit_b("and", a, b, 1, (long long)(a & b));
    emit_b("or", a, b, 1, (long long)(a | b));
    emit_b("xor", a, b, 1, (long long)(a ^ b));
    emit_b("lt", a, b, 1, (long long)(a < b));
    emit_b("le", a, b, 1, (long long)(a <= b));
    emit_b("gt", a, b, 1, (long long)(a > b));
    emit_b("ge", a, b, 1, (long long)(a >= b));
    emit_b("eq", a, b, 1, (long long)(a == b));
    emit_b("ne", a, b, 1, (long long)(a != b));
    if (b != 0 && !(a == INT32_MIN && b == -1)) {
      emit_b("div", a, b, 1, (long long)(a / b));
      emit_b("mod", a, b, 1, (long long)(a % b));
    }
    /* Unsigned. */
    emit_b("add", ua, ub, 0, (long long)(uint32_t)(ua + ub));
    emit_b("sub", ua, ub, 0, (long long)(uint32_t)(ua - ub));
    emit_b("mul", ua, ub, 0, (long long)(uint32_t)(ua * ub));
    emit_b("and", ua, ub, 0, (long long)(ua & ub));
    emit_b("or", ua, ub, 0, (long long)(ua | ub));
    emit_b("xor", ua, ub, 0, (long long)(ua ^ ub));
    emit_b("lt", ua, ub, 0, (long long)(ua < ub));
    emit_b("ge", ua, ub, 0, (long long)(ua >= ub));
    if (ub != 0u) {
      emit_b("div", ua, ub, 0, (long long)(ua / ub));
      emit_b("mod", ua, ub, 0, (long long)(ua % ub));
    }
  }
}

static void unop_section(void) {
  for (int n = 0; n < 300; n++) {
    volatile int32_t a = rng_i32();
    uint32_t ua = (uint32_t)a;
    printf("U neg %" PRId32 " 32 1 %" PRId32 "\n", a, (int32_t)(0u - ua));
    printf("U not %" PRId32 " 32 1 %" PRId32 "\n", a, (int32_t)~a);
    printf("U lnot %" PRId32 " 32 1 %d\n", a, !a);
    printf("U neg %" PRIu32 " 32 0 %" PRIu32 "\n", ua, (uint32_t)(0u - ua));
    printf("U not %" PRIu32 " 32 0 %" PRIu32 "\n", ua, (uint32_t)~ua);
  }
}

static void emit_f64(double d) {
  uint64_t bits;
  memcpy(&bits, &d, sizeof bits);
  printf("F %" PRIu32 " %" PRIu32 " 1\n", (uint32_t)(bits >> 32), (uint32_t)bits);
}

static void emit_f32(float f) {
  uint32_t bits;
  memcpy(&bits, &f, sizeof bits);
  printf("F 0 %" PRIu32 " 0\n", bits);
}

static void float_section(void) {
  volatile double pz = 0.0;
  volatile double nz = -0.0;
  volatile double one = 1.0;
  volatile double big = 1.7976931348623157e308;
  volatile double tiny = 4.9406564584124654e-324;
  volatile double inf = one / pz;
  volatile double ninf = one / nz;
  volatile double nan = pz / pz;
  volatile float fpz = 0.0f;
  volatile float fnz = -0.0f;
  volatile float fone = 1.0f;
  volatile float finf = fone / fpz;
  volatile float fnan = fpz / fpz;
  uint64_t bpz, bnz;
  double dpz = pz, dnz = nz;
  emit_f64(pz);
  emit_f64(nz);
  emit_f64(one);
  emit_f64(-one);
  emit_f64(big);
  emit_f64(tiny);
  emit_f64(inf);
  emit_f64(ninf);
  emit_f64(0.1);
  emit_f32(fpz);
  emit_f32(fnz);
  emit_f32(fone);
  emit_f32(finf);
  emit_f32(0.1f);
  for (int n = 0; n < 100; n++) {
    double d = (double)rng_i32() / 7.0;
    float f = (float)rng_i32() / 3.0f;
    emit_f64(d);
    emit_f32(f);
  }
  memcpy(&bpz, &dpz, sizeof bpz);
  memcpy(&bnz, &dnz, sizeof bnz);
  printf("Q pos_zero_eq_neg_zero %d\n", pz == nz);
  printf("Q pos_zero_bits_eq_neg_zero_bits %d\n", bpz == bnz);
  printf("Q nan_eq_nan %d\n", nan == nan);
  printf("Q single_pos_zero_eq_neg_zero %d\n", fpz == fnz);
  printf("Q single_nan_eq_nan %d\n", fnan == fnan);
  printf("Q inv_pos_zero_eq_inv_neg_zero %d\n", inf == ninf);
}

static void scenario_section(void) {
  for (int id = 0; id < 300; id++) {
    int cells[4];
    int *ptrs[2];
    int t0 = rng_range(0, 3);
    int t1 = rng_range(0, 3);
    for (int j = 0; j < 4; j++) {
      cells[j] = rng_range(-9, 9);
    }
    ptrs[0] = &cells[t0];
    ptrs[1] = &cells[t1];
    printf("S %d init %d %d %d %d %d %d\n", id, cells[0], cells[1], cells[2], cells[3], t0, t1);
    for (int step = 0; step < 14; step++) {
      int kind = rng_range(0, 9);
      int k = rng_range(0, 1);
      int j = rng_range(0, 3);
      int v = rng_range(-99, 99);
      if (kind <= 1) {
        ptrs[k] = &cells[j];
        printf("S %d pset %d %d\n", id, k, j);
      } else if (kind <= 4) {
        *ptrs[k] = v;
        printf("S %d w %d %d\n", id, k, v);
      } else if (kind <= 6) {
        cells[j] = v;
        printf("S %d cw %d %d\n", id, j, v);
      } else {
        printf("S %d r %d %d\n", id, k, *ptrs[k]);
      }
    }
    printf("S %d r 0 %d\n", id, *ptrs[0]);
    printf("S %d r 1 %d\n", id, *ptrs[1]);
    printf("S %d end\n", id);
  }
}

int main(void) {
  wrap_section();
  binop_section();
  unop_section();
  float_section();
  scenario_section();
  return 0;
}
