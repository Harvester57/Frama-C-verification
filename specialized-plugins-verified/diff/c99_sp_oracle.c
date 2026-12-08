/* UB-free C99 ground-truth oracle for SpecializedPlugins_core (Stage 46).
 * Compiled 4 ways (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror)
 * plus gcc ASan+UBSan; emits >= 30 deterministic KEY=VALUE lines replayed
 * by Part E (diff_probe_extracted.ml) against the extracted Rocq model.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct PadStruct {
  char tag;
  int val;
};

static int volatile_read_counter = 0;

static int read_vol_trace(const volatile int *p) {
  volatile_read_counter += 1;
  return *p;
}

static int for_continue_sum(int n) {
  int sum = 0;
  for (int i = 0; i < n; i++) {
    if ((i % 2) == 0) {
      continue;
    }
    sum += i;
  }
  return sum;
}

static int inout_cond_write_read(int cond, int init_x) {
  int x = init_x;
  if (cond != 0) {
    x = 100;
  }
  return x + 1;
}

static int inout_array_compound(int x, int y) {
  int arr[3] = { x, y, 0 };
  return arr[0] * 10 + arr[1] + arr[2];
}

static int loop_u8_wrap_iters(void) {
  uint8_t i = 250u;
  int steps = 0;
  while (steps < 10) {
    i = (uint8_t)(i + 1u);
    steps += 1;
  }
  return (int)i;
}

static int loop_dowhile_iters(int start, int bound) {
  int i = start;
  int count = 0;
  do {
    count += 1;
    i += 1;
  } while (i < bound);
  return count;
}

static int loop_desc_iters(int init, int step, int bound) {
  int i = init;
  int count = 0;
  while (i > bound) {
    count += 1;
    i -= step;
  }
  return count;
}

int main(void) {
  /* 1. Overlapping memmove (SP-10 ground truth) */
  unsigned char buf_fwd[4] = { 10u, 20u, 30u, 40u };
  memmove(buf_fwd + 1, buf_fwd, 2u);
  printf("MEMMOVE_FWD_0=%u\n", (unsigned)buf_fwd[0]);
  printf("MEMMOVE_FWD_1=%u\n", (unsigned)buf_fwd[1]);
  printf("MEMMOVE_FWD_2=%u\n", (unsigned)buf_fwd[2]);
  printf("MEMMOVE_FWD_3=%u\n", (unsigned)buf_fwd[3]);

  unsigned char buf_bwd[4] = { 10u, 20u, 30u, 40u };
  memmove(buf_bwd, buf_bwd + 1, 2u);
  printf("MEMMOVE_BWD_0=%u\n", (unsigned)buf_bwd[0]);
  printf("MEMMOVE_BWD_1=%u\n", (unsigned)buf_bwd[1]);
  printf("MEMMOVE_BWD_2=%u\n", (unsigned)buf_bwd[2]);

  /* 2. memset alignment & byte values (SP-11 ground truth) */
  unsigned char arr_c[6] = { 0u, 0u, 0u, 0u, 0u, 0u };
  memset(arr_c, 0x5A, sizeof(arr_c));
  int all_5a = 1;
  for (size_t k = 0; k < sizeof(arr_c); k++) {
    if (arr_c[k] != 0x5Au) {
      all_5a = 0;
    }
  }
  printf("MEMSET_CHAR6_ALL_5A=%d\n", all_5a);
  printf("MEMSET_CHAR6_SIZE=%u\n", (unsigned)sizeof(arr_c));

  int zero_i = 12345;
  memset(&zero_i, 0, sizeof(zero_i));
  printf("MEMSET_INT_ZERO=%d\n", zero_i);

  int neg_one = 0;
  memset(&neg_one, 0xFF, sizeof(neg_one));
  printf("MEMSET_INT_FF=%d\n", neg_one);

  bool b_val = true;
  memset(&b_val, 0, sizeof(b_val));
  printf("MEMSET_BOOL_ZERO=%d\n", b_val ? 1 : 0);

  /* 3. memcmp on padding structs & IEEE-754 +0.0 vs -0.0 (SP-12 ground truth) */
  struct PadStruct ps1;
  struct PadStruct ps2;
  memset(&ps1, 0, sizeof(ps1));
  memset(&ps2, 0, sizeof(ps2));
  ps1.tag = 'A';
  ps1.val = 42;
  ps2.tag = 'A';
  ps2.val = 42;
  size_t pad_end = offsetof(struct PadStruct, val);
  unsigned char *p1 = (unsigned char *)&ps1;
  unsigned char *p2 = (unsigned char *)&ps2;
  for (size_t k = 1; k < pad_end; k++) {
    p1[k] = 0x00u;
    p2[k] = 0xFFu;
  }
  printf("MEMCMP_PAD_FIELDS_EQ=%d\n", (ps1.tag == ps2.tag && ps1.val == ps2.val) ? 1 : 0);
  printf("MEMCMP_PAD_BYTES_NEQ=%d\n", (memcmp(&ps1, &ps2, sizeof(ps1)) != 0) ? 1 : 0);

  double zp = 0.0;
  double zn = -0.0;
  printf("MEMCMP_ZERO_FLOAT_EQ=%d\n", (zp == zn) ? 1 : 0);
  printf("MEMCMP_ZERO_BYTES_NEQ=%d\n", (memcmp(&zp, &zn, sizeof(double)) != 0) ? 1 : 0);

  /* 4. calloc element count & zero-init (SP-13 ground truth) */
  size_t c_num = 2u;
  size_t c_sz = 8u;
  size_t c_bytes = c_num * c_sz;
  size_t c_int_elems = c_bytes / sizeof(int);
  int *c_ptr = (int *)calloc(c_num, c_sz);
  int c_all_zero = (c_ptr != NULL) ? 1 : 0;
  if (c_ptr != NULL) {
    for (size_t k = 0; k < c_int_elems; k++) {
      if (c_ptr[k] != 0) {
        c_all_zero = 0;
      }
    }
    free(c_ptr);
  }
  printf("CALLOC_ELEM_COUNT=%u\n", (unsigned)c_int_elems);
  printf("CALLOC_ALL_ZERO=%d\n", c_all_zero);

  /* 5. for-loop continue unrolling (SP-15 ground truth) */
  printf("FOR_CONT_SUM_6=%d\n", for_continue_sum(6));
  printf("FOR_CONT_SUM_10=%d\n", for_continue_sum(10));

  /* 6. inout conditional write + compound init + volatile read (SP-18..SP-20) */
  printf("INOUT_COND_0=%d\n", inout_cond_write_read(0, 7));
  printf("INOUT_COND_1=%d\n", inout_cond_write_read(1, 7));
  printf("INOUT_COMP_INIT=%d\n", inout_array_compound(3, 5));

  /* 7. loop_analysis wraparound, descending, and do-while counts (SP-24..SP-26) */
  printf("LOOP_U8_WRAP_END=%d\n", loop_u8_wrap_iters());
  printf("LOOP_DOWHILE_0_1=%d\n", loop_dowhile_iters(0, 1));
  printf("LOOP_DOWHILE_5_1=%d\n", loop_dowhile_iters(5, 1));
  printf("LOOP_DESC_10_2_0=%d\n", loop_desc_iters(10, 2, 0));

  /* 8. volatile access trace order & absorbing mul (SP-30, SP-31, SP-34) */
  volatile int vreg = 17;
  volatile_read_counter = 0;
  int v1 = read_vol_trace(&vreg) * 0;
  vreg = 23;
  int v2 = read_vol_trace(&vreg);
  printf("VOL_ABSORB_VAL=%d\n", v1);
  printf("VOL_SECOND_VAL=%d\n", v2);
  printf("VOL_TRACE_COUNT=%d\n", volatile_read_counter);

  /* 9. constant_propagation IEEE-754 double precision (SP-35 ground truth) */
  uint64_t u1 = 0x3fd5555555555555ULL;
  uint64_t u2 = 0x3fd5555555555556ULL;
  double d1 = 0.0;
  double d2 = 0.0;
  memcpy(&d1, &u1, sizeof(double));
  memcpy(&d2, &u2, sizeof(double));
  char s1[32];
  char s2[32];
  snprintf(s1, sizeof(s1), "%.12g", d1);
  snprintf(s2, sizeof(s2), "%.12g", d2);
  printf("CP_DOUBLE_DISTINCT=%d\n", (d1 != d2) ? 1 : 0);
  printf("CP_DOUBLE_12G_COLLIDE=%d\n", (strcmp(s1, s2) == 0) ? 1 : 0);

  /* 10. Aorai left-associative subtraction & relation guard (SP-01, SP-08) */
  int sub_left = (10 - 3) - 2;
  int rel_both = (0 < 1) && (0 <= 1);
  printf("AORAI_SUB_LEFT=%d\n", sub_left);
  printf("AORAI_REL_LT_LE=%d\n", rel_both ? 1 : 0);

  return 0;
}
