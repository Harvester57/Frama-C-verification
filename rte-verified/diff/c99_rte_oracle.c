/* Part A: UB-free C99 ground truth for Rte_core.

   Every operation is performed only after a C99 guard shows it defined
   (the same guards RTE emits), so the program is UB-free by construction;
   run_diff.sh compiles it with gcc and clang at -O0 and -O2 (byte-identical
   output required) and with gcc ASan+UBSan (no report allowed).

   Records (one per line):
     ARITH <op> <kind> <a> <b> <result>   integer operation of the given kind
     F2I <kind> <f64 bits> <result>       (kind)x of a double in range
     F2I32 <kind> <f32 bits> <result>     (kind)x of a float in range
     FADD32 <a bits> <b bits> <sum bits>  binary32 addition
     FADD64 <a bits> <b bits> <sum bits>  binary64 addition
     FACT <name> <0|1>                    C99 facts the model relies on
   The extracted harness (Part E) replays every ARITH / F2I / FADD record
   through api_eval / api_f32_add / api_f64_add. */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>

static uint64_t bits64(double x) { uint64_t u; memcpy(&u, &x, sizeof u); return u; }
static uint32_t bits32(float x) { uint32_t u; memcpy(&u, &x, sizeof u); return u; }

static const char *OPS[] = {"add", "sub", "mul", "div", "mod", "shl", "shr", "band", "bor", "bxor"};

static const int IV[] = {INT_MIN, -100000, -7, -1, 0, 1, 2, 7, 31, 100000, INT_MAX};
static const unsigned UV[] = {0u, 1u, 2u, 7u, 31u, 65535u, 2147483648u, 4294967295u};
static const long long LV[] = {LLONG_MIN, -4294967296LL, -7LL, -1LL, 0LL, 1LL, 3LL, 63LL,
                               4294967296LL, LLONG_MAX};

static int add_ok_ll(long long a, long long b) {
  return !((b > 0 && a > LLONG_MAX - b) || (b < 0 && a < LLONG_MIN - b));
}
static int sub_ok_ll(long long a, long long b) {
  return !((b < 0 && a > LLONG_MAX + b) || (b > 0 && a < LLONG_MIN + b));
}
static int mul_ok_ll(long long a, long long b) {
  if (a == 0 || b == 0) return 1;
  if (a > 0) {
    if (b > 0) return a <= LLONG_MAX / b;
    return b >= LLONG_MIN / a;
  }
  if (b > 0) return a >= LLONG_MIN / b;
  return a >= LLONG_MAX / b;
}

static unsigned long n_records = 0;

static void rec_int(int op, int a, int b) {
  long long wa = a, wb = b, r;
  switch (op) {
  case 0: r = wa + wb; if (r < INT_MIN || r > INT_MAX) return; break;
  case 1: r = wa - wb; if (r < INT_MIN || r > INT_MAX) return; break;
  case 2: r = wa * wb; if (r < INT_MIN || r > INT_MAX) return; break;
  case 3: if (b == 0 || (a == INT_MIN && b == -1)) return; r = a / b; break;
  case 4: if (b == 0 || (a == INT_MIN && b == -1)) return; r = a % b; break;
  case 5:
    if (b < 0 || b >= 32 || a < 0) return;
    if (wa > (long long)INT_MAX >> b) return;
    r = a << b; break;
  case 6: if (b < 0 || b >= 32 || a < 0) return; r = a >> b; break;
  case 7: r = a & b; break;
  case 8: r = a | b; break;
  default: r = a ^ b; break;
  }
  printf("ARITH %s int %d %d %lld\n", OPS[op], a, b, r);
  n_records++;
}

static void rec_uint(int op, unsigned a, unsigned b) {
  unsigned r;
  switch (op) {
  case 0: r = a + b; break;
  case 1: r = a - b; break;
  case 2: r = a * b; break;
  case 3: if (b == 0u) return; r = a / b; break;
  case 4: if (b == 0u) return; r = a % b; break;
  case 5: if (b >= 32u) return; r = a << b; break;
  case 6: if (b >= 32u) return; r = a >> b; break;
  case 7: r = a & b; break;
  case 8: r = a | b; break;
  default: r = a ^ b; break;
  }
  printf("ARITH %s uint %u %u %u\n", OPS[op], a, b, r);
  n_records++;
}

static void rec_ll(int op, long long a, long long b) {
  long long r;
  switch (op) {
  case 0: if (!add_ok_ll(a, b)) return; r = a + b; break;
  case 1: if (!sub_ok_ll(a, b)) return; r = a - b; break;
  case 2: if (!mul_ok_ll(a, b)) return; r = a * b; break;
  case 3: if (b == 0 || (a == LLONG_MIN && b == -1)) return; r = a / b; break;
  case 4: if (b == 0 || (a == LLONG_MIN && b == -1)) return; r = a % b; break;
  case 5:
    if (b < 0 || b >= 64 || a < 0) return;
    if (a > LLONG_MAX >> b) return;
    r = a << b; break;
  case 6: if (b < 0 || b >= 64 || a < 0) return; r = a >> b; break;
  case 7: r = a & b; break;
  case 8: r = a | b; break;
  default: r = a ^ b; break;
  }
  printf("ARITH %s ll %lld %lld %lld\n", OPS[op], a, b, r);
  n_records++;
}

static const double DV[] = {0.0, -0.0, 0.5, -0.5, 1.0, -1.75, 7.9, -7.9, 100.25, 65535.5,
                            2147483647.0, 2147483647.75, -2147483648.0, -2147483648.75,
                            4294967295.0, 4294967295.5, 3e9, -3e9, 1e10, -1e10,
                            9223372036854774784.0, -9223372036854775808.0, 1e19, 1e20};

static void rec_f2i(double x) {
  /* the RTE float_to_int guards: -2^31 - 1 < x < 2^31, -1 < x < 2^32, ... */
  if (x > -2147483649.0 && x < 2147483648.0) {
    printf("F2I int %" PRIu64 " %d\n", bits64(x), (int)x);
    n_records++;
  }
  if (x > -1.0 && x < 4294967296.0) {
    printf("F2I uint %" PRIu64 " %u\n", bits64(x), (unsigned)x);
    n_records++;
  }
  if (x >= -9223372036854775808.0 && x < 9223372036854775808.0) {
    printf("F2I ll %" PRIu64 " %lld\n", bits64(x), (long long)x);
    n_records++;
  }
}

static void rec_f2i32(float x) {
  if (x > -2147483649.0f && x < 2147483648.0f) {
    printf("F2I32 int %" PRIu32 " %d\n", bits32(x), (int)x);
    n_records++;
  }
}

int main(void) {
  size_t i, j;
  int op;
  const float FV[] = {0.5f, 1.0f, 64.0f, 2147483520.0f, -2147483520.0f, 3.25f, 1e10f, 16777216.0f, 1.0f / 3.0f};
  for (op = 0; op < 10; op++) {
    for (i = 0; i < sizeof IV / sizeof IV[0]; i++)
      for (j = 0; j < sizeof IV / sizeof IV[0]; j++) rec_int(op, IV[i], IV[j]);
    for (i = 0; i < sizeof UV / sizeof UV[0]; i++)
      for (j = 0; j < sizeof UV / sizeof UV[0]; j++) rec_uint(op, UV[i], UV[j]);
    for (i = 0; i < sizeof LV / sizeof LV[0]; i++)
      for (j = 0; j < sizeof LV / sizeof LV[0]; j++) rec_ll(op, LV[i], LV[j]);
  }
  for (i = 0; i < sizeof DV / sizeof DV[0]; i++) rec_f2i(DV[i]);
  for (i = 0; i < sizeof FV / sizeof FV[0]; i++) {
    rec_f2i32(FV[i]);
    for (j = 0; j < sizeof FV / sizeof FV[0]; j++) {
      volatile float s = FV[i] + FV[j];
      printf("FADD32 %" PRIu32 " %" PRIu32 " %" PRIu32 "\n", bits32(FV[i]), bits32(FV[j]), bits32(s));
      n_records++;
    }
  }
  for (i = 0; i < sizeof DV / sizeof DV[0]; i++)
    for (j = 0; j < sizeof DV / sizeof DV[0]; j += 3) {
      volatile double s = DV[i] + DV[j];
      printf("FADD64 %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", bits64(DV[i]), bits64(DV[j]), bits64(s));
      n_records++;
    }
  {
    volatile float a = 2147483520.0f, b = 64.0f;
    volatile float s = a + b;
    volatile double d = 9223372036854774784.0, e = 512.0;
    volatile double t = d + e;
    printf("FACT quot_truncates_toward_zero %d\n", (-7 / 2 == -3) && (7 / -2 == -3));
    printf("FACT rem_has_sign_of_dividend %d\n", (-7 % 2 == -1) && (7 % -2 == 1));
    printf("FACT int_is_32_bit %d\n", INT_MAX == 2147483647 && INT_MIN == -INT_MAX - 1);
    printf("FACT long_long_is_64_bit %d\n", LLONG_MAX == 9223372036854775807LL);
    printf("FACT unsigned_wraps %d\n", (unsigned)(UINT_MAX + 1u) == 0u);
    printf("FACT f32_sum_rounds_to_2p31 %d\n", s == 2147483648.0f);
    printf("FACT f32_exact_sum_below_2p31 %d\n", 2147483520.0 + 64.0 < 2147483648.0);
    printf("FACT f64_sum_rounds_to_2p63 %d\n", t == 9223372036854775808.0);
    printf("FACT f2i_truncates %d\n", (int)7.9 == 7 && (int)-7.9 == -7);
    printf("FACT shift_by_zero_identity %d\n", (INT_MAX << 0) == INT_MAX);
    printf("FACT records_written %d\n", n_records >= 500);
  }
  return 0;
}
