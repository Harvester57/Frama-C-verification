/* UB-free C99 ground-truth oracle for FromPdgSlicing_core (Stage 43).
 * Compiled 4 ways (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror)
 * plus gcc ASan+UBSan; outputs structured lines replayed by Part E
 * (diff_probe_extracted.ml) against the extracted Rocq model.
 */
#include <stdio.h>

/* 1. From non-interference ground truth: array CompoundInit (FPS-01) */
static int fn_array_init(int x) {
  int a[2] = { x, 0 };
  return a[0];
}

/* 2. Partial array CompoundInit implicit zero (FPS-07) */
static int fn_partial_array_init(int x) {
  int a[2] = { x };
  return a[1];
}

/* 3. Conditional control-dependence */
static int fn_branch_ctrl(int c, int x, int y) {
  int out = y;
  if (c != 0) {
    out = x;
  }
  return out;
}

/* 4. Loop control-dependence and accumulator */
static int fn_loop_sum(int n, int step, int dead_var) {
  int acc = 0;
  int dead = dead_var * 3 + 7;
  int i = 0;
  while (i < n) {
    acc = acc + step;
    dead = dead + 1;
    i = i + 1;
  }
  (void)dead;
  return acc;
}

/* 5. Nested loop (FPS-06 ground truth: cond=1 returns 0, cond=0 returns 1) */
static int fn_nested_loop(int cond, int a, int b) {
  int x = 0;
  int y = 0;
  if (cond != 0) {
    do {
      do {
        x = x + 1;
        b = b - 1;
      } while (b > 0);
      a = a - 1;
    } while (a > 0);
  } else {
    y = 1;
  }
  (void)x;
  return y;
}

/* 6. Sliced version of fn_loop_sum (criterion: acc) */
static int fn_loop_sum_sliced(int n, int step) {
  int acc = 0;
  int i = 0;
  while (i < n) {
    acc = acc + step;
    i = i + 1;
  }
  return acc;
}

/* 7. Sequential + dead branch slicing equivalence */
static int fn_seq_orig(int a, int b, int c) {
  int r = a + 2 * b;
  int d = c * c + 1;
  if (d > 0) {
    d = d - 1;
  }
  (void)d;
  return r;
}

static int fn_seq_sliced(int a, int b) {
  int r = a + 2 * b;
  return r;
}

/* 8. Forward impact mutation witness */
static void fn_impact_prog(int x, int y, int *o1, int *o2, int *o3) {
  int t = x * 2 + 1;
  *o1 = t + 3;
  *o2 = y * 5;
  if (x > 0) {
    *o3 = 10;
  } else {
    *o3 = 20;
  }
}

/* 9. Indirect store non-interference */
static int fn_indirect_store(int sel, int val, int base0, int base1) {
  int arr[2];
  arr[0] = base0;
  arr[1] = base1;
  int idx = (sel != 0) ? 1 : 0;
  arr[idx] = val;
  return arr[0] * 100 + arr[1];
}

int main(void) {
  /* Part A.1: array CompoundInit sensitivity */
  int r1a = fn_array_init(5);
  int r1b = fn_array_init(9);
  printf("FROM_ARR_INIT 5 9 %d %d %d\n", r1a, r1b, r1a != r1b ? 1 : 0);

  /* Part A.2: partial array CompoundInit implicit zero */
  int p1 = fn_partial_array_init(7);
  int p2 = fn_partial_array_init(42);
  printf("PDG_PARTIAL_INIT 7 42 %d %d %d\n", p1, p2, (p1 == 0 && p2 == 0) ? 1 : 0);

  /* Part A.3: branch control-dependence */
  printf("FROM_BRANCH 0 5 10 %d\n", fn_branch_ctrl(0, 5, 10));
  printf("FROM_BRANCH 1 5 10 %d\n", fn_branch_ctrl(1, 5, 10));
  printf("FROM_BRANCH 1 8 10 %d\n", fn_branch_ctrl(1, 8, 10));
  printf("FROM_BRANCH 0 8 10 %d\n", fn_branch_ctrl(0, 8, 10));

  /* Part A.4: loop non-interference & slice equivalence */
  for (int n = 0; n <= 4; n++) {
    int step = n + 2;
    int orig1 = fn_loop_sum(n, step, 11);
    int orig2 = fn_loop_sum(n, step, 999);
    int sl = fn_loop_sum_sliced(n, step);
    printf("SLICE_LOOP %d %d %d %d %d\n", n, step, orig1, orig2, sl);
  }

  /* Part A.5: nested loop FPS-06 ground truth */
  printf("NESTED_LOOP 1 1 1 %d\n", fn_nested_loop(1, 1, 1));
  printf("NESTED_LOOP 0 1 1 %d\n", fn_nested_loop(0, 1, 1));
  printf("NESTED_LOOP 1 3 2 %d\n", fn_nested_loop(1, 3, 2));

  /* Part A.6: sequential slice equivalence */
  for (int a = -2; a <= 2; a++) {
    int b = a + 3;
    int o1 = fn_seq_orig(a, b, 10);
    int o2 = fn_seq_orig(a, b, -50);
    int sl = fn_seq_sliced(a, b);
    printf("SLICE_SEQ %d %d %d %d %d\n", a, b, o1, o2, sl);
  }

  /* Part A.7: impact mutation witness */
  int a1 = 0, a2 = 0, a3 = 0;
  int b1 = 0, b2 = 0, b3 = 0;
  fn_impact_prog(1, 4, &a1, &a2, &a3);
  fn_impact_prog(0, 4, &b1, &b2, &b3);
  printf("IMPACT_MUT_X %d %d %d\n",
         a1 != b1 ? 1 : 0, a2 != b2 ? 1 : 0, a3 != b3 ? 1 : 0);

  fn_impact_prog(1, 4, &a1, &a2, &a3);
  fn_impact_prog(1, 9, &b1, &b2, &b3);
  printf("IMPACT_MUT_Y %d %d %d\n",
         a1 != b1 ? 1 : 0, a2 != b2 ? 1 : 0, a3 != b3 ? 1 : 0);

  /* Part A.8: indirect store sensitivity */
  printf("INDIRECT_STORE 0 7 1 2 %d\n", fn_indirect_store(0, 7, 1, 2));
  printf("INDIRECT_STORE 1 7 1 2 %d\n", fn_indirect_store(1, 7, 1, 2));
  printf("INDIRECT_STORE 1 9 1 2 %d\n", fn_indirect_store(1, 9, 1, 2));

  return 0;
}
