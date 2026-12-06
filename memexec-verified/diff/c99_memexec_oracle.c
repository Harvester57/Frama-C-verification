/* Real C99 ground-truth oracle for MemExec_core verification.

   42 strictly UB-free C99 programs exercising interprocedural call caching
   (memexec), input/output footprint restriction (inout), relational domain
   couplings across calls, pointer aliasing, loops/branches with calls, and
   direct/mutual recursion with caller-frame pointer writes.

   Build contract: gcc and clang, -std=c99 -O2 / -O0 -Wall -Wextra -Werror;
   the four binaries print byte-identical output and pass ASan+UBSan. */

#include <stdint.h>

#define MAXP 4
#define MAXO 6
#define SNAP_CAP 2048

static long long g_obs_val[MAXO];
static int g_obs_tag[MAXO];

static int g_snap_point[SNAP_CAP];
static long long g_snap_val[SNAP_CAP];
static int g_snap_n = 0;
static int g_snap_overflow = 0;

#define OBSERVE(slot, value)                                 \
    do {                                                     \
        g_obs_val[(slot)] = (long long)(value);              \
        g_obs_tag[(slot)] = g_obs_tag[(slot)] + 1;           \
    } while (0)

#define SNAP(point, expr)                                    \
    do {                                                     \
        if (g_snap_n < SNAP_CAP) {                           \
            g_snap_point[g_snap_n] = (point);                \
            g_snap_val[g_snap_n] = (long long)(expr);        \
            g_snap_n = g_snap_n + 1;                         \
        } else {                                             \
            g_snap_overflow = 1;                             \
        }                                                    \
    } while (0)

typedef struct {
    int lo;
    int hi;
} range_t;

/* HELPERS-BEGIN */
static int g_a = 0;
static int g_b = 0;
static int g_c = 0;
static int g_unrel = 0;
static int g_arr[8] = {0};
static int *g_ptr = (int *)0;

typedef struct {
    int f1;
    int f2;
} pair_t;

static pair_t g_pair = {0, 0};

static int h_add(int x, int y) {
    return x + y;
}

static int h_square(int x) {
    return x * x;
}

static void h_set_ga(int v) {
    g_a = v;
}

static void h_inc_gb(int d) {
    g_b = g_b + d;
}

static void h_read_ga_write_gb(void) {
    g_b = g_a * 2 + 1;
}

static void h_swap(int *p, int *q) {
    int tmp = *p;
    *p = *q;
    *q = tmp;
}

static void h_write_ptr(int *p, int v) {
    *p = v;
}

static void h_weak_arr(int idx, int v) {
    if (idx >= 0 && idx < 8) {
        g_arr[idx] = v;
    }
}

static void h_partial_pair(int flag, int v) {
    if (flag) {
        g_pair.f1 = v;
    } else {
        g_pair.f2 = v;
    }
}

/*@ assigns \nothing; */
static int h_rec_fact(int n) {
    if (n <= 1) {
        return 1;
    }
    return n * h_rec_fact(n - 1);
}

/*@ assigns \nothing; */
static int h_rec_sum(int n) {
    if (n <= 0) {
        return 0;
    }
    return n + h_rec_sum(n - 1);
}

/*@ assigns \nothing; */
static int h_rec_fib(int n) {
    if (n <= 1) {
        return n;
    }
    return h_rec_fib(n - 1) + h_rec_fib(n - 2);
}

/*@ assigns \nothing; */
static int h_rec_gcd(int a, int b) {
    if (b == 0) {
        return a;
    }
    return h_rec_gcd(b, a % b);
}

/*@ assigns \nothing; */
static int h_mrec_odd(int n);

/*@ assigns \nothing; */
static int h_mrec_even(int n) {
    if (n == 0) {
        return 1;
    }
    return h_mrec_odd(n - 1);
}

/*@ assigns \nothing; */
static int h_mrec_odd(int n) {
    if (n == 0) {
        return 0;
    }
    return h_mrec_even(n - 1);
}

/*@ behavior p_null:
      assumes p == \null;
      assigns g_c;
    behavior p_valid:
      assumes p != \null;
      assigns g_c, *p;
    complete behaviors;
    disjoint behaviors; */
static void h_rec_ptr_caller_local(int n, int *p) {
    int x = n * 3 + 1;
    int y = x + 2;
    if (p != (int *)0) {
        *p = *p + 10;
    }
    if (n > 0) {
        h_rec_ptr_caller_local(n - 1, &x);
        g_c = x + y;
    }
}

/*@ behavior p_null:
      assumes p == \null;
      assigns g_a, g_b;
    behavior p_valid:
      assumes p != \null;
      assigns g_a, g_b, *p;
    complete behaviors;
    disjoint behaviors; */
static void h_rec_early_ptr(int n, int *p) {
    if (p != (int *)0) {
        *p = 77;
        return;
    }
    int x = n + 5;
    int y = x + 1;
    if (n > 0) {
        h_rec_early_ptr(n - 1, &x);
        g_a = x;
        g_b = y;
    }
}

/*@ behavior gp_null:
      assumes g_ptr == \null;
      assigns g_a, g_ptr;
    behavior gp_valid:
      assumes g_ptr != \null;
      assigns g_a, g_ptr, *g_ptr;
    complete behaviors;
    disjoint behaviors; */
static void h_rec_global_ptr(int n) {
    int loc = n + 10;
    if (n > 0) {
        g_ptr = &loc;
        h_rec_global_ptr(n - 1);
        g_a = loc;
        g_ptr = (int *)0;
    } else if (g_ptr != (int *)0) {
        *g_ptr = 55;
    }
}

static int h_chain_b(int x) {
    g_b = g_a + x;
    return g_b;
}

static int h_chain_a(int x) {
    g_a = x + 1;
    return h_chain_b(2);
}
/* HELPERS-END */

/* PROG-BEGIN id=0 name=pure_cache_hit */
/* IN x 0 3 */
/* IN y 1 4 */
/* OBS r1 */
/* OBS r2 */
static void prog_0(int x, int y) {
    int r1 = h_add(x, y);
    g_unrel = 111;
    int r2 = h_add(x, y);
    SNAP(1, r1);
    SNAP(2, r2);
    OBSERVE(0, r1);
    OBSERVE(1, r2);
}
/* PROG-END id=0 */

/* PROG-BEGIN id=1 name=unrelated_global_hit */
/* IN v 0 4 */
/* OBS o1 */
/* OBS o2 */
static void prog_1(int v) {
    g_a = v;
    g_unrel = 10;
    h_read_ga_write_gb();
    int o1 = g_b;
    g_unrel = 999;
    h_read_ga_write_gb();
    int o2 = g_b;
    SNAP(1, o1);
    SNAP(2, o2);
    OBSERVE(0, o1);
    OBSERVE(1, o2);
}
/* PROG-END id=1 */

/* PROG-BEGIN id=2 name=sure_output_overwrite */
/* IN v 1 5 */
/* OBS o1 */
/* OBS o2 */
static void prog_2(int v) {
    g_a = 1;
    h_set_ga(v);
    int o1 = g_a;
    g_a = 200;
    h_set_ga(v);
    int o2 = g_a;
    SNAP(1, o1);
    SNAP(2, o2);
    OBSERVE(0, o1);
    OBSERVE(1, o2);
}
/* PROG-END id=2 */

/* PROG-BEGIN id=3 name=weak_update_global */
/* IN d 0 3 */
/* OBS o1 */
/* OBS o2 */
static void prog_3(int d) {
    g_b = 10;
    h_inc_gb(d);
    int o1 = g_b;
    g_b = 10;
    h_inc_gb(d);
    int o2 = g_b;
    SNAP(1, o1);
    SNAP(2, o2);
    OBSERVE(0, o1);
    OBSERVE(1, o2);
}
/* PROG-END id=3 */

/* PROG-BEGIN id=4 name=weak_update_different_pre */
/* IN d 1 3 */
/* OBS o1 */
/* OBS o2 */
static void prog_4(int d) {
    g_b = 10;
    h_inc_gb(d);
    int o1 = g_b;
    g_b = 20;
    h_inc_gb(d);
    int o2 = g_b;
    SNAP(1, o1);
    SNAP(2, o2);
    OBSERVE(0, o1);
    OBSERVE(1, o2);
}
/* PROG-END id=4 */

/* PROG-BEGIN id=5 name=array_weak_update */
/* IN i 0 2 */
/* OBS a0 */
/* OBS a1 */
static void prog_5(int i) {
    g_arr[0] = 1;
    g_arr[1] = 2;
    h_weak_arr(i, 7);
    int a0 = g_arr[0];
    int a1 = g_arr[1];
    SNAP(1, a0);
    SNAP(2, a1);
    OBSERVE(0, a0);
    OBSERVE(1, a1);
}
/* PROG-END id=5 */

/* PROG-BEGIN id=6 name=array_replay_hit */
/* IN v 1 4 */
/* OBS s1 */
/* OBS s2 */
static void prog_6(int v) {
    g_arr[2] = 0;
    h_weak_arr(2, v);
    int s1 = g_arr[2];
    g_arr[2] = 0;
    g_unrel = 42;
    h_weak_arr(2, v);
    int s2 = g_arr[2];
    OBSERVE(0, s1);
    OBSERVE(1, s2);
}
/* PROG-END id=6 */

/* PROG-BEGIN id=7 name=struct_partial_write */
/* IN flag 0 1 */
/* OBS f1 */
/* OBS f2 */
static void prog_7(int flag) {
    g_pair.f1 = 3;
    g_pair.f2 = 4;
    h_partial_pair(flag, 9);
    int f1 = g_pair.f1;
    int f2 = g_pair.f2;
    OBSERVE(0, f1);
    OBSERVE(1, f2);
}
/* PROG-END id=7 */

/* PROG-BEGIN id=8 name=ptr_swap_disjoint */
/* IN a 0 3 */
/* IN b 1 4 */
/* OBS oa */
/* OBS ob */
static void prog_8(int a, int b) {
    int x = a;
    int y = b;
    h_swap(&x, &y);
    OBSERVE(0, x);
    OBSERVE(1, y);
}
/* PROG-END id=8 */

/* PROG-BEGIN id=9 name=ptr_swap_alias_self */
/* IN a 0 5 */
/* OBS ox */
static void prog_9(int a) {
    int x = a;
    h_swap(&x, &x);
    OBSERVE(0, x);
}
/* PROG-END id=9 */

/* PROG-BEGIN id=10 name=ptr_write_local_twice */
/* IN a 0 3 */
/* OBS x1 */
/* OBS x2 */
static void prog_10(int a) {
    int x = 0;
    h_write_ptr(&x, a + 1);
    int x1 = x;
    h_write_ptr(&x, a + 2);
    int x2 = x;
    OBSERVE(0, x1);
    OBSERVE(1, x2);
}
/* PROG-END id=10 */

/* PROG-BEGIN id=11 name=relational_preserve_across_call */
/* IN x 0 4 */
/* OBS diff */
static void prog_11(int x) {
    int a = x;
    int b = a + 3;
    g_a = 0;
    h_set_ga(5);
    int diff = b - a;
    SNAP(1, diff);
    OBSERVE(0, diff);
}
/* PROG-END id=11 */

/* PROG-BEGIN id=12 name=relational_killed_by_call */
/* IN x 0 4 */
/* OBS diff */
static void prog_12(int x) {
    int a = x;
    int b = a + 1;
    h_write_ptr(&a, 20);
    int diff = b - a;
    SNAP(1, diff);
    OBSERVE(0, diff);
}
/* PROG-END id=12 */

/* PROG-BEGIN id=13 name=relational_memexec_kill */
/* IN x 0 3 */
/* OBS d1 */
/* OBS d2 */
static void prog_13(int x) {
    int a = x;
    int b = a + 1;
    g_a = a;
    h_set_ga(10);
    int d1 = b - g_a;
    g_a = a;
    h_set_ga(10);
    int d2 = b - g_a;
    OBSERVE(0, d1);
    OBSERVE(1, d2);
}
/* PROG-END id=13 */

/* PROG-BEGIN id=14 name=transitive_relation_chain */
/* IN k 0 3 */
/* OBS o1 */
/* OBS o2 */
static void prog_14(int k) {
    g_a = k;
    g_b = g_a;
    g_c = g_b;
    int o1 = h_add(g_c, 1);
    g_a = k;
    g_b = g_a;
    g_c = g_b + 5;
    int o2 = h_add(g_c, 1);
    OBSERVE(0, o1);
    OBSERVE(1, o2);
}
/* PROG-END id=14 */

/* PROG-BEGIN id=15 name=nested_call_chain */
/* IN x 0 4 */
/* OBS r1 */
/* OBS r2 */
static void prog_15(int x) {
    int r1 = h_chain_a(x);
    g_unrel = 77;
    int r2 = h_chain_a(x);
    OBSERVE(0, r1);
    OBSERVE(1, r2);
}
/* PROG-END id=15 */

/* PROG-BEGIN id=16 name=loop_cached_calls */
/* IN n 1 4 */
/* OBS sum */
static void prog_16(int n) {
    int s = 0;
    for (int i = 0; i < n; i++) {
        s += h_square(2);
    }
    OBSERVE(0, s);
}
/* PROG-END id=16 */

/* PROG-BEGIN id=17 name=loop_varying_arg_calls */
/* IN n 1 4 */
/* OBS sum */
static void prog_17(int n) {
    int s = 0;
    for (int i = 0; i < n; i++) {
        s += h_square(i);
    }
    OBSERVE(0, s);
}
/* PROG-END id=17 */

/* PROG-BEGIN id=18 name=branch_different_calls */
/* IN c 0 1 */
/* OBS res */
static void prog_18(int c) {
    int r;
    if (c) {
        r = h_add(3, 4);
    } else {
        r = h_add(3, 4);
    }
    OBSERVE(0, r);
}
/* PROG-END id=18 */

/* PROG-BEGIN id=19 name=rec_fact_small */
/* IN n 0 4 */
/* OBS f */
static void prog_19(int n) {
    int f = h_rec_fact(n);
    OBSERVE(0, f);
}
/* PROG-END id=19 */

/* PROG-BEGIN id=20 name=rec_sum_small */
/* IN n 0 4 */
/* OBS s */
static void prog_20(int n) {
    int s = h_rec_sum(n);
    OBSERVE(0, s);
}
/* PROG-END id=20 */

/* PROG-BEGIN id=21 name=rec_fib_small */
/* IN n 0 4 */
/* OBS f */
static void prog_21(int n) {
    int f = h_rec_fib(n);
    OBSERVE(0, f);
}
/* PROG-END id=21 */

/* PROG-BEGIN id=22 name=rec_gcd */
/* IN a 2 6 */
/* IN b 1 4 */
/* OBS g */
static void prog_22(int a, int b) {
    int g = h_rec_gcd(a, b);
    OBSERVE(0, g);
}
/* PROG-END id=22 */

/* PROG-BEGIN id=23 name=mutual_rec_even_odd */
/* IN n 0 4 */
/* OBS e */
/* OBS o */
static void prog_23(int n) {
    int e = h_mrec_even(n);
    int o = h_mrec_odd(n);
    OBSERVE(0, e);
    OBSERVE(1, o);
}
/* PROG-END id=23 */

/* PROG-BEGIN id=24 name=rec_caller_ptr_alias */
/* IN n 0 2 */
/* OBS c */
static void prog_24(int n) {
    g_c = 0;
    h_rec_ptr_caller_local(n, (int *)0);
    OBSERVE(0, g_c);
}
/* PROG-END id=24 */

/* PROG-BEGIN id=25 name=rec_early_ptr_rel */
/* IN n 1 2 */
/* OBS a */
/* OBS b */
static void prog_25(int n) {
    g_a = 0;
    g_b = 0;
    h_rec_early_ptr(n, (int *)0);
    OBSERVE(0, g_a);
    OBSERVE(1, g_b);
}
/* PROG-END id=25 */

/* PROG-BEGIN id=26 name=rec_global_ptr_caller_local */
/* IN n 0 2 */
/* OBS a */
static void prog_26(int n) {
    g_a = 0;
    g_ptr = (int *)0;
    h_rec_global_ptr(n);
    OBSERVE(0, g_a);
}
/* PROG-END id=26 */

/* PROG-BEGIN id=27 name=rec_memexec_repeat */
/* IN n 0 2 */
/* OBS s1 */
/* OBS s2 */
static void prog_27(int n) {
    int s1 = h_rec_sum(n);
    g_unrel = 88;
    int s2 = h_rec_sum(n);
    OBSERVE(0, s1);
    OBSERVE(1, s2);
}
/* PROG-END id=27 */

/* PROG-BEGIN id=28 name=multi_arg_alias_ptr */
/* IN x 0 3 */
/* OBS a */
/* OBS b */
static void prog_28(int x) {
    int a = x;
    int b = x + 1;
    h_write_ptr(&a, 10);
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=28 */

/* PROG-BEGIN id=29 name=conditional_alias */
/* IN c 0 1 */
/* OBS a */
/* OBS b */
static void prog_29(int c) {
    int a = 1;
    int b = 2;
    int *p = c ? &a : &b;
    h_write_ptr(p, 9);
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=29 */

/* PROG-BEGIN id=30 name=equality_preserved_over_pure_call */
/* IN x 0 4 */
/* OBS eq */
static void prog_30(int x) {
    int a = x + 1;
    int b = a;
    int r = h_add(x, 2);
    int eq = (a == b) ? r : -1;
    OBSERVE(0, eq);
}
/* PROG-END id=30 */

/* PROG-BEGIN id=31 name=equality_killed_via_global */
/* IN x 0 4 */
/* OBS d */
static void prog_31(int x) {
    g_a = x;
    int y = g_a;
    h_set_ga(100);
    int d = (g_a == y) ? 1 : 0;
    OBSERVE(0, d);
}
/* PROG-END id=31 */

/* PROG-BEGIN id=32 name=symbolic_array_index_across_call */
/* IN idx 0 2 */
/* OBS v */
static void prog_32(int idx) {
    g_arr[0] = 3;
    g_arr[1] = 4;
    g_arr[2] = 5;
    int x = g_arr[idx];
    h_set_ga(12);
    int v = g_arr[idx] + x;
    OBSERVE(0, v);
}
/* PROG-END id=32 */

/* PROG-BEGIN id=33 name=bitwise_across_memexec */
/* IN x 0 7 */
/* OBS r1 */
/* OBS r2 */
static void prog_33(int x) {
    int r1 = h_add(x & 3, 1);
    g_unrel = 5;
    int r2 = h_add(x & 3, 1);
    OBSERVE(0, r1);
    OBSERVE(1, r2);
}
/* PROG-END id=33 */

/* PROG-BEGIN id=34 name=signed_arith_cache_miss_diff_arg */
/* IN x -2 2 */
/* OBS a */
/* OBS b */
static void prog_34(int x) {
    int a = h_square(x);
    int b = h_square(x + 1);
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=34 */

/* PROG-BEGIN id=35 name=global_output_in_branch */
/* IN c 0 1 */
/* OBS a */
/* OBS b */
static void prog_35(int c) {
    g_a = 1;
    g_b = 2;
    if (c) {
        h_set_ga(10);
    } else {
        h_inc_gb(5);
    }
    OBSERVE(0, g_a);
    OBSERVE(1, g_b);
}
/* PROG-END id=35 */

/* PROG-BEGIN id=36 name=two_level_pure_call */
/* IN x 0 3 */
/* OBS r */
static void prog_36(int x) {
    int a = h_add(x, 1);
    int b = h_add(x, 1);
    int r = h_add(a, b);
    OBSERVE(0, r);
}
/* PROG-END id=36 */

/* PROG-BEGIN id=37 name=rec_with_unrelated_global */
/* IN n 0 2 */
/* OBS s */
/* OBS u */
static void prog_37(int n) {
    g_unrel = 33;
    int s = h_rec_sum(n);
    int u = g_unrel;
    OBSERVE(0, s);
    OBSERVE(1, u);
}
/* PROG-END id=37 */

/* PROG-BEGIN id=38 name=rec_depth_boundary */
/* IN n 0 3 */
/* OBS s */
static void prog_38(int n) {
    int s = h_rec_sum(n);
    OBSERVE(0, s);
}
/* PROG-END id=38 */

/* PROG-BEGIN id=39 name=void_call_reduced_arg */
/* IN x 0 4 */
/* OBS r */
static void prog_39(int x) {
    g_a = x;
    h_read_ga_write_gb();
    int r = g_b + x;
    OBSERVE(0, r);
}
/* PROG-END id=39 */

/* PROG-BEGIN id=40 name=loop_rec_call */
/* IN n 1 3 */
/* OBS acc */
static void prog_40(int n) {
    int acc = 0;
    for (int i = 0; i <= n; i++) {
        acc += h_rec_sum(i);
    }
    OBSERVE(0, acc);
}
/* PROG-END id=40 */

/* PROG-BEGIN id=41 name=cached_swap_sequence */
/* IN a 0 3 */
/* IN b 1 4 */
/* OBS ox */
/* OBS oy */
static void prog_41(int a, int b) {
    int x = a;
    int y = b;
    h_swap(&x, &y);
    h_swap(&x, &y);
    OBSERVE(0, x);
    OBSERVE(1, y);
}
/* PROG-END id=41 */

/* DRIVER */
#include <stdio.h>
#include <string.h>

typedef struct {
    int id;
    int n_params;
    range_t ranges[MAXP];
    int n_obs;
    void (*fn)(const int *args);
} prog_desc_t;

static void w_0(const int *a) { prog_0(a[0], a[1]); }
static void w_1(const int *a) { prog_1(a[0]); }
static void w_2(const int *a) { prog_2(a[0]); }
static void w_3(const int *a) { prog_3(a[0]); }
static void w_4(const int *a) { prog_4(a[0]); }
static void w_5(const int *a) { prog_5(a[0]); }
static void w_6(const int *a) { prog_6(a[0]); }
static void w_7(const int *a) { prog_7(a[0]); }
static void w_8(const int *a) { prog_8(a[0], a[1]); }
static void w_9(const int *a) { prog_9(a[0]); }
static void w_10(const int *a) { prog_10(a[0]); }
static void w_11(const int *a) { prog_11(a[0]); }
static void w_12(const int *a) { prog_12(a[0]); }
static void w_13(const int *a) { prog_13(a[0]); }
static void w_14(const int *a) { prog_14(a[0]); }
static void w_15(const int *a) { prog_15(a[0]); }
static void w_16(const int *a) { prog_16(a[0]); }
static void w_17(const int *a) { prog_17(a[0]); }
static void w_18(const int *a) { prog_18(a[0]); }
static void w_19(const int *a) { prog_19(a[0]); }
static void w_20(const int *a) { prog_20(a[0]); }
static void w_21(const int *a) { prog_21(a[0]); }
static void w_22(const int *a) { prog_22(a[0], a[1]); }
static void w_23(const int *a) { prog_23(a[0]); }
static void w_24(const int *a) { prog_24(a[0]); }
static void w_25(const int *a) { prog_25(a[0]); }
static void w_26(const int *a) { prog_26(a[0]); }
static void w_27(const int *a) { prog_27(a[0]); }
static void w_28(const int *a) { prog_28(a[0]); }
static void w_29(const int *a) { prog_29(a[0]); }
static void w_30(const int *a) { prog_30(a[0]); }
static void w_31(const int *a) { prog_31(a[0]); }
static void w_32(const int *a) { prog_32(a[0]); }
static void w_33(const int *a) { prog_33(a[0]); }
static void w_34(const int *a) { prog_34(a[0]); }
static void w_35(const int *a) { prog_35(a[0]); }
static void w_36(const int *a) { prog_36(a[0]); }
static void w_37(const int *a) { prog_37(a[0]); }
static void w_38(const int *a) { prog_38(a[0]); }
static void w_39(const int *a) { prog_39(a[0]); }
static void w_40(const int *a) { prog_40(a[0]); }
static void w_41(const int *a) { prog_41(a[0], a[1]); }

static const prog_desc_t PROGS[42] = {
    {0, 2, {{0, 3}, {1, 4}}, 2, w_0},
    {1, 1, {{0, 4}}, 2, w_1},
    {2, 1, {{1, 5}}, 2, w_2},
    {3, 1, {{0, 3}}, 2, w_3},
    {4, 1, {{1, 3}}, 2, w_4},
    {5, 1, {{0, 2}}, 2, w_5},
    {6, 1, {{1, 4}}, 2, w_6},
    {7, 1, {{0, 1}}, 2, w_7},
    {8, 2, {{0, 3}, {1, 4}}, 2, w_8},
    {9, 1, {{0, 5}}, 1, w_9},
    {10, 1, {{0, 3}}, 2, w_10},
    {11, 1, {{0, 4}}, 1, w_11},
    {12, 1, {{0, 4}}, 1, w_12},
    {13, 1, {{0, 3}}, 2, w_13},
    {14, 1, {{0, 3}}, 2, w_14},
    {15, 1, {{0, 4}}, 2, w_15},
    {16, 1, {{1, 4}}, 1, w_16},
    {17, 1, {{1, 4}}, 1, w_17},
    {18, 1, {{0, 1}}, 1, w_18},
    {19, 1, {{0, 4}}, 1, w_19},
    {20, 1, {{0, 4}}, 1, w_20},
    {21, 1, {{0, 4}}, 1, w_21},
    {22, 2, {{2, 6}, {1, 4}}, 1, w_22},
    {23, 1, {{0, 4}}, 2, w_23},
    {24, 1, {{0, 2}}, 1, w_24},
    {25, 1, {{1, 2}}, 2, w_25},
    {26, 1, {{0, 2}}, 1, w_26},
    {27, 1, {{0, 2}}, 2, w_27},
    {28, 1, {{0, 3}}, 2, w_28},
    {29, 1, {{0, 1}}, 2, w_29},
    {30, 1, {{0, 4}}, 1, w_30},
    {31, 1, {{0, 4}}, 1, w_31},
    {32, 1, {{0, 2}}, 1, w_32},
    {33, 1, {{0, 7}}, 2, w_33},
    {34, 1, {{-2, 2}}, 2, w_34},
    {35, 1, {{0, 1}}, 2, w_35},
    {36, 1, {{0, 3}}, 1, w_36},
    {37, 1, {{0, 2}}, 2, w_37},
    {38, 1, {{0, 3}}, 1, w_38},
    {39, 1, {{0, 4}}, 1, w_39},
    {40, 1, {{1, 3}}, 1, w_40},
    {41, 2, {{0, 3}, {1, 4}}, 2, w_41}
};

static int g_records = 0;

static void run_one(const prog_desc_t *p, const int *args) {
    memset(g_obs_val, 0, sizeof(g_obs_val));
    memset(g_obs_tag, 0, sizeof(g_obs_tag));
    g_snap_n = 0;
    g_snap_overflow = 0;
    g_a = 0; g_b = 0; g_c = 0; g_unrel = 0;
    memset(g_arr, 0, sizeof(g_arr));
    g_ptr = (int *)0;
    g_pair.f1 = 0; g_pair.f2 = 0;

    p->fn(args);

    for (int i = 0; i < g_snap_n; i++) {
        printf("S %d %d", p->id, g_snap_point[i]);
        for (int k = 0; k < p->n_params; k++) {
            printf(" %d", args[k]);
        }
        printf(" | %lld\n", g_snap_val[i]);
        g_records++;
    }
    printf("R %d", p->id);
    for (int k = 0; k < p->n_params; k++) {
        printf(" %d", args[k]);
    }
    printf(" |");
    for (int s = 0; s < p->n_obs; s++) {
        printf(" %lld", g_obs_val[s]);
    }
    printf("\n");
    g_records++;
}

int main(void) {
    for (int idx = 0; idx < 42; idx++) {
        const prog_desc_t *p = &PROGS[idx];
        int args[MAXP] = {0};
        if (p->n_params == 1) {
            for (int a0 = p->ranges[0].lo; a0 <= p->ranges[0].hi; a0++) {
                args[0] = a0;
                run_one(p, args);
            }
        } else if (p->n_params == 2) {
            for (int a0 = p->ranges[0].lo; a0 <= p->ranges[0].hi; a0++) {
                for (int a1 = p->ranges[1].lo; a1 <= p->ranges[1].hi; a1++) {
                    args[0] = a0;
                    args[1] = a1;
                    run_one(p, args);
                }
            }
        }
    }
    printf("TOTAL %d\n", g_records);
    return 0;
}
