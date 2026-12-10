/*
 * Part A C99 ground-truth oracle for EvaGap_core (Stage 50).
 *
 * Strictly ISO C99, UB-free, compiles cleanly under:
 *   gcc/clang x -O0/-O2 with -std=c99 -Wall -Wextra -Werror -lm
 *   gcc -std=c99 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -lm
 *
 * Emits deterministic KEY=VAL lines covering Areas 1-4 so Part E extracted
 * OCaml verification and Part B/C live Eva runs can cross-check concrete
 * ground truth.
 */
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- Area 1a: Bitwise, alignment, and small-set arithmetic ---- */
static void run_area1_bitwise_and_align(void) {
  static const uint32_t vals[8] = {
      0u, 1u, 7u, 16u, 0x00ff00ffu, 0x12345678u, 0x80000001u, 0xffffffffu};
  for (int i = 0; i < 8; i++) {
    for (int j = 0; j < 8; j++) {
      uint32_t a = vals[i];
      uint32_t b = vals[j];
      printf("A1_BIT %d %d %u %u %u %u\n", i, j, a & b, a | b, a ^ b, ~a);
    }
  }
  static const uint32_t offsets[10] = {0u, 1u, 3u, 4u, 7u, 8u, 12u, 15u, 16u, 64u};
  static const uint32_t aligns[4] = {1u, 2u, 4u, 8u};
  for (int i = 0; i < 10; i++) {
    for (int k = 0; k < 4; k++) {
      uint32_t al = aligns[k];
      uint32_t off = offsets[i];
      uint32_t rem = off % al;
      uint32_t aligned_down = off - rem;
      uint32_t aligned_up = (rem == 0u) ? off : (aligned_down + al);
      printf("A1_ALIGN %u %u %u %u %u\n", off, al, rem, aligned_down, aligned_up);
    }
  }
  /* Small-set union/inter/min/max over sorted distinct integers. */
  static const int32_t s1[4] = {-8, 0, 4, 12};
  static const int32_t s2[4] = {-4, 0, 4, 16};
  int32_t inter_cnt = 0;
  int32_t inter_sum = 0;
  for (int i = 0; i < 4; i++) {
    for (int j = 0; j < 4; j++) {
      if (s1[i] == s2[j]) {
        inter_cnt++;
        inter_sum += s1[i];
      }
    }
  }
  printf("A1_INTSET %d %d %d %d\n", inter_cnt, inter_sum, s1[0], s2[3]);
}

/* ---- Area 1b: Byte-level offsetmap-as-value reads/writes ---- */
static void run_area1_offsm_bytes(void) {
  unsigned char buf[8];
  memset(buf, 0, sizeof(buf));
  uint32_t w0 = 0x11223344u;
  uint32_t w1 = 0x55667788u;
  memcpy(buf, &w0, 4);
  memcpy(buf + 4, &w1, 4);
  /* Overwrite middle 2 bytes (offset 3..4) and read back full 8 bytes. */
  uint16_t mid = 0xaabbU;
  memcpy(buf + 3, &mid, 2);
  uint32_t r0 = 0u, r1 = 0u, rmid = 0u;
  memcpy(&r0, buf, 4);
  memcpy(&r1, buf + 4, 4);
  memcpy(&rmid, buf + 2, 4);
  printf("A1_OFFSM %08x %08x %08x\n", r0, r1, rmid);

  /* Strided byte updates matching offsetmap validity/overlap. */
  unsigned char arr[16];
  for (unsigned int i = 0; i < 16; i++) {
    arr[i] = (unsigned char)((i * 13u + 7u) & 0xffu);
  }
  uint32_t acc = 0u;
  for (unsigned int i = 0; i <= 12; i += 4) {
    uint32_t v = 0u;
    memcpy(&v, arr + i, 4);
    acc ^= v;
    printf("A1_OFFSM_WORD %u %08x\n", i, v);
  }
  printf("A1_OFFSM_XOR %08x\n", acc);
}

/* ---- Area 2: Bounded FIFO mqueue, mutex/join visibility, scoping ---- */
typedef struct {
  int32_t data[4];
  int head;
  int tail;
  int count;
} FifoQ;

static int fifo_push(FifoQ *q, int32_t v) {
  if (q->count >= 4) return 0;
  q->data[q->tail] = v;
  q->tail = (q->tail + 1) % 4;
  q->count++;
  return 1;
}

static int fifo_pop(FifoQ *q, int32_t *out) {
  if (q->count <= 0) return 0;
  *out = q->data[q->head];
  q->head = (q->head + 1) % 4;
  q->count--;
  return 1;
}

static int32_t bounded_rec(int depth, int32_t acc) {
  if (depth <= 0) return acc;
  return bounded_rec(depth - 1, acc + depth * 3);
}

static void run_area2_mthread_and_engine(void) {
  FifoQ q;
  memset(&q, 0, sizeof(q));
  int ok1 = fifo_push(&q, 10);
  int ok2 = fifo_push(&q, 20);
  int ok3 = fifo_push(&q, 30);
  int ok4 = fifo_push(&q, 40);
  int ok5 = fifo_push(&q, 50); /* full -> 0 */
  int32_t v1 = -1, v2 = -1, v3 = -1;
  int p1 = fifo_pop(&q, &v1);
  int ok6 = fifo_push(&q, 60);
  int p2 = fifo_pop(&q, &v2);
  int p3 = fifo_pop(&q, &v3);
  printf("A2_MQUEUE %d %d %d %d %d %d %d %d %d %d %d %d %d\n",
         ok1, ok2, ok3, ok4, ok5, ok6, p1, v1, p2, v2, p3, v3, q.count);

  /* Simulated priority-masked interrupt preemption & thread-join write visibility. */
  int32_t shared_x = 1;
  int mask_prio = 2;
  int irq_prios[4] = {1, 2, 3, 5};
  for (int i = 0; i < 4; i++) {
    int preempt = (irq_prios[i] > mask_prio) ? 1 : 0;
    if (preempt) shared_x += irq_prios[i] * 10;
    printf("A2_IRQ %d %d %d\n", irq_prios[i], preempt, shared_x);
  }

  /* Bounded recursion + watchpoint/split style deterministic trace. */
  for (int d = 0; d <= 6; d++) {
    printf("A2_REC %d %d\n", d, bounded_rec(d, 5));
  }
}

/* ---- Area 3: Loop unroll, split-return, WTO/SCC fixpoint ---- */
static int32_t split_return_fn(int32_t x) {
  if (x < 0) return -1;
  if (x == 0) return 0;
  return 1;
}

static void run_area3_partition_and_wto(void) {
  for (int32_t x = -3; x <= 3; x++) {
    int32_t r = split_return_fn(x);
    int32_t post = (r == 0) ? 100 : (r > 0 ? x + 10 : -x + 20);
    printf("A3_SPLIT %d %d %d\n", x, r, post);
  }
  /* Auto loop unroll exact iteration & exit check. */
  for (int bound = 0; bound <= 8; bound++) {
    int sum = 0;
    int iters = 0;
    for (int i = 0; i < bound; i++) {
      sum += (i * 2 + 1);
      iters++;
    }
    printf("A3_UNROLL %d %d %d\n", bound, iters, sum);
  }
  /* Fixed-point monotone iteration on a 4-node cyclic graph with WTO head 1. */
  int state[4] = {1, 0, 0, 0};
  for (int step = 0; step < 6; step++) {
    int next[4];
    next[0] = state[0];
    next[1] = (state[0] > state[3]) ? state[0] : state[3];
    next[2] = state[1] + 1;
    if (next[2] > 5) next[2] = 5;
    next[3] = state[2];
    int changed = 0;
    for (int i = 0; i < 4; i++) {
      if (next[i] != state[i]) changed = 1;
      state[i] = next[i];
    }
    printf("A3_WTO %d %d %d %d %d %d\n", step, changed, state[0], state[1], state[2], state[3]);
  }
}

/* ---- Area 4: Float/FMA/long-double and Field_interval rational bounds ---- */
static uint64_t dbl_bits(double x) {
  uint64_t u = 0;
  memcpy(&u, &x, sizeof(u));
  return u;
}

static void run_area4_float_and_field(void) {
  /* FMA vs split mul+add precision difference (catastrophic cancellation). */
  double a = 1.0 + 0x1p-27;
  double b = 1.0 - 0x1p-27;
  double c = -1.0;
  volatile double prod = a * b;
  double fma_res = fma(a, b, c);
  double split_res = prod + c;
  printf("A4_FMA %016llx %016llx %d\n",
         (unsigned long long)dbl_bits(fma_res),
         (unsigned long long)dbl_bits(split_res),
         (fma_res != split_res) ? 1 : 0);

  /* NaN and infinity classification predicates. */
  double specials[4] = {0.0, -0.0, INFINITY, -INFINITY};
  for (int i = 0; i < 4; i++) {
    printf("A4_SPEC %d %d %d %d\n",
           i, isfinite(specials[i]) ? 1 : 0,
           isinf(specials[i]) ? 1 : 0,
           signbit(specials[i]) ? 1 : 0);
  }
  double nanv = NAN;
  printf("A4_NAN %d %d\n", isnan(nanv) ? 1 : 0, isfinite(nanv) ? 1 : 0);

  /* Field_interval exact integer-scaled rational arithmetic (scale = 1000). */
  static const int32_t lows[4] = {-4, -2, 1, 3};
  static const int32_t highs[4] = {-1, 2, 4, 6};
  for (int i = 0; i < 4; i++) {
    for (int j = 0; j < 4; j++) {
      int32_t add_lo = lows[i] + lows[j];
      int32_t add_hi = highs[i] + highs[j];
      int32_t sub_lo = lows[i] - highs[j];
      int32_t sub_hi = highs[i] - lows[j];
      int32_t p[4] = {
          lows[i] * lows[j], lows[i] * highs[j],
          highs[i] * lows[j], highs[i] * highs[j]};
      int32_t mul_lo = p[0], mul_hi = p[0];
      for (int k = 1; k < 4; k++) {
        if (p[k] < mul_lo) mul_lo = p[k];
        if (p[k] > mul_hi) mul_hi = p[k];
      }
      int zero_in_rhs = (lows[j] <= 0 && highs[j] >= 0) ? 1 : 0;
      printf("A4_FIELD %d %d %d %d %d %d %d %d %d\n",
             i, j, add_lo, add_hi, sub_lo, sub_hi, mul_lo, mul_hi, zero_in_rhs);
    }
  }
}

int main(void) {
  run_area1_bitwise_and_align();
  run_area1_offsm_bytes();
  run_area2_mthread_and_engine();
  run_area3_partition_and_wto();
  run_area4_float_and_field();
  return 0;
}
