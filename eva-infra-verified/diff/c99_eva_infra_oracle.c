/* 4-way C99 + ASan/UBSan concrete oracle for EvaInfra_core.
 * Compiled with gcc/clang at -O2/-O0 (-std=c99 -Wall -Wextra -Werror)
 * and clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all.
 * Emits deterministic KEY=VALUE lines replayed by diff_probe.ml (Part E).
 */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct padded_s {
  char c;
  int i;
};

static uint32_t f32_bits(float f) {
  uint32_t u = 0;
  memcpy(&u, &f, sizeof(u));
  return u;
}

static int switch_cfg(int x) {
  int acc = 0;
  for (int i = 0; i < 6; i++) {
    switch ((x + i) % 4) {
      case 0:
        acc += 1;
        /* fall through */
      case 1:
        acc += 2;
        break;
      case 2:
        continue;
      default:
        acc += 5;
        break;
    }
    if (acc > 12) {
      break;
    }
  }
  return acc;
}

int main(void) {
  /* 1. IEEE 754 NaN relational semantics (#140) */
  volatile double vz = 0.0;
  double nan_v = vz / vz;
  double one_v = 1.0;
  printf("NAN_NOT_LT=%d\n", (!(nan_v < one_v)) == 1 ? 1 : 0);
  printf("NAN_GE=%d\n", (nan_v >= one_v) ? 1 : 0);
  printf("NAN_NOT_LE=%d\n", (!(nan_v <= one_v)) == 1 ? 1 : 0);
  printf("NAN_GT=%d\n", (nan_v > one_v) ? 1 : 0);
  printf("NAN_EQ=%d\n", (nan_v == one_v) ? 1 : 0);
  printf("NAN_NE=%d\n", (nan_v != one_v) ? 1 : 0);

  /* Finite comparisons agree with invert_relation */
  double vals[4] = { -2.0, -0.0, 0.0, 2.0 };
  for (int i = 0; i < 4; i++) {
    for (int j = 0; j < 4; j++) {
      int nlt = (!(vals[i] < vals[j])) ? 1 : 0;
      int ge = (vals[i] >= vals[j]) ? 1 : 0;
      printf("FIN_CMP_%d_%d=%d:%d\n", i, j, nlt, ge);
    }
  }

  /* 2. C99 LAnd/LOr normalization (#141) */
  volatile int v1 = 1;
  volatile int v42 = 42;
  volatile int v0 = 0;
  printf("LAND_1_42=%d\n", (v1 && v42) ? 1 : 0);
  printf("LAND_1_0=%d\n", (v1 && v0) ? 1 : 0);
  printf("LOR_0_42=%d\n", (v0 || v42) ? 1 : 0);
  printf("LOR_0_0=%d\n", (v0 || v0) ? 1 : 0);

  /* 3. Exact single rounding vs double rounding for int64 -> float (#141) */
  int64_t n = (INT64_C(1) << 54) + (INT64_C(1) << 30) + INT64_C(1);
  volatile int64_t vn = n;
  float f_single = (float)vn;
  double d_mid = (double)vn;
  float f_double = (float)d_mid;
  printf("F32_SINGLE_BITS=%u\n", (unsigned)f32_bits(f_single));
  printf("F32_DOUBLE_BITS=%u\n", (unsigned)f32_bits(f_double));

  /* 4. Integer & _Bool bounds (#144) */
  unsigned char u2 = 2;
  _Bool b2 = (_Bool)u2;
  printf("BOOL_OF_2=%d\n", (int)b2);
  printf("INT32_BOUNDS=%d:%d\n", INT_MIN, INT_MAX);
  printf("UINT32_MAX=%u\n", UINT_MAX);

  /* 5. Initialized padded structs (#147) */
  struct padded_s arr[2];
  arr[0].c = 1;
  arr[0].i = 2;
  arr[1].c = 3;
  arr[1].i = 4;
  for (int k = 0; k < 2; k++) {
    printf("PADDED_%d=%d:%d\n", k, (int)arr[k].c, arr[k].i);
  }

  /* 6. CFG switch / loop / break / continue */
  for (int x = 0; x < 6; x++) {
    printf("CFG_%d=%d\n", x, switch_cfg(x));
  }

  return 0;
}
