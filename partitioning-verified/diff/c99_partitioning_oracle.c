/* Real C99 ground-truth oracle for Partitioning_core verification.

   Purpose
   -------
   This file holds 40 small, strictly UB-free C99 test programs exercising
   Frama-C Eva's state partitioning, automatic loop unrolling, return-value
   splitting, Bourdoncle WTO widening delay/period/hints, and multi-domain
   interactions:
     - Group 1 (ids  1.. 8): slevel_partitioning (branch correlation, splitting, merging)
     - Group 2 (ids  9..18): auto_loop_unroll (bounded loops, break/continue/goto, nested)
     - Group 3 (ids 19..25): unroll_hazards (unsigned wrap, aliased/cond counters, volatile)
     - Group 4 (ids 26..31): split_return (bool/enum/ptr/struct/float return splitting)
     - Group 5 (ids 32..37): wto_widening (widening delay/period, nested WTO, merge_after_loop)
     - Group 6 (ids 38..40): multidomain_partition (slevel/unroll + octagon/gauges/sym_locs)

   Build contract: gcc and clang, -std=c99 -O2 / -O0 -Wall -Wextra -Werror,
   plus clang -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all;
   all binaries print byte-identical output.

   Program grammar
   ---------------
     / * PROG-BEGIN id=<n> name=<ident> * /
     / * GROUP <group> * /
     / * IN <param> <lo> <hi> * /
     / * OBS <name> <kind> * /
     static void prog_<n>(...) { ... / * EPILOGUE * / OBSERVE_*(...); }
     / * PROG-END id=<n> * /
*/

#define MAXP 4
#define MAXO 6

static unsigned long long g_obs_int[MAXO];
static double g_obs_flt[MAXO];
static int g_obs_tag[MAXO];

#define OBSERVE_INT(slot, expr) \
    do { g_obs_int[(slot)] = (unsigned long long)(long long)(expr); g_obs_tag[(slot)] = 1; } while (0)
#define OBSERVE_UINT(slot, expr) \
    do { g_obs_int[(slot)] = (unsigned long long)(expr); g_obs_tag[(slot)] = 1; } while (0)
#define OBSERVE_FLT(slot, expr) \
    do { g_obs_flt[(slot)] = (double)(expr); g_obs_tag[(slot)] = 2; } while (0)

/* TYPES-BEGIN */
struct SplitRes {
    int ok;
    int val;
};

static int helper_try_compute(int x, int *out)
{
    if (x >= 0) {
        *out = x * 2 + 1;
        return 1;
    }
    return 0;
}

static int helper_classify(int x, int *out)
{
    if (x < 0) {
        *out = -x;
        return -1;
    } else if (x == 0) {
        *out = 42;
        return 0;
    } else {
        *out = x + 10;
        return 1;
    }
}

static const int *helper_lookup(const int *buf, int len, int idx)
{
    if (idx >= 0 && idx < len) {
        return &buf[idx];
    }
    return (const int *)0;
}

static struct SplitRes helper_struct_ret(int x)
{
    struct SplitRes r;
    if (x > 5) {
        r.ok = 1;
        r.val = x - 5;
    } else {
        r.ok = 0;
        r.val = 0;
    }
    return r;
}

static int helper_float_try(int x, double *out)
{
    if (x > 0) {
        *out = (double)x * 0.5;
        return 1;
    }
    return 0;
}
/* TYPES-END */

/* =========================================================================
   Group 1: State partitioning & slevel splitting/merging (ids 1..8)
   ========================================================================= */

/* PROG-BEGIN id=1 name=slevel_branch_corr */
/* GROUP slevel_partitioning */
/* IN x -10 10 */
/* OBS r int */
/* OBS y int */
static void prog_1(int x)
{
    int y, z, r;
    if (x > 0) {
        y = 1;
        z = 10;
    } else {
        y = 0;
        z = 20;
    }
    if (y == 1) {
        r = z - 10;
    } else {
        r = z - 20;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, y);
}
/* PROG-END id=1 */

/* PROG-BEGIN id=2 name=slevel_multi_flag */
/* GROUP slevel_partitioning */
/* IN x 0 2 */
/* OBS r int */
static void prog_2(int x)
{
    int a = 0, b = 0, flag = 0, r = 0;
    if (x == 0) {
        flag = 0;
        a = 3;
        b = 7;
    } else if (x == 1) {
        flag = 1;
        a = 6;
        b = 4;
    } else {
        flag = 2;
        a = 9;
        b = 1;
    }
    if (flag == 0) {
        r = a + b - 10;
    } else if (flag == 1) {
        r = a + b - 10;
    } else {
        r = a + b - 10;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=2 */

/* PROG-BEGIN id=3 name=slevel_disj_div */
/* GROUP slevel_partitioning */
/* IN x -5 5 */
/* OBS v int */
/* OBS d int */
static void prog_3(int x)
{
    int d, v;
    if (x == 0) {
        d = 1;
        v = 0;
    } else {
        d = x;
        v = 120 / d;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, v);
    OBSERVE_INT(1, d);
}
/* PROG-END id=3 */

/* PROG-BEGIN id=4 name=slevel_budget_merge */
/* GROUP slevel_partitioning */
/* IN a 0 1 */
/* IN b 0 1 */
/* IN c 0 1 */
/* OBS r int */
/* OBS tag int */
static void prog_4(int a, int b, int c)
{
    int acc = 0;
    int tag = 0;
    if (a != 0) {
        acc += 1;
        tag += 1;
    } else {
        acc += 10;
        tag += 0;
    }
    if (b != 0) {
        acc += 2;
        tag += 2;
    } else {
        acc += 20;
        tag += 0;
    }
    if (c != 0) {
        acc += 4;
        tag += 4;
    } else {
        acc += 40;
        tag += 0;
    }
    int r = acc;
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, tag);
}
/* PROG-END id=4 */

/* PROG-BEGIN id=5 name=slevel_array_index */
/* GROUP slevel_partitioning */
/* IN k 0 7 */
/* OBS r int */
/* OBS idx int */
static void prog_5(int k)
{
    int arr[4] = { 10, 20, 30, 40 };
    int idx;
    int ok;
    if (k < 4) {
        idx = k;
        ok = 1;
    } else {
        idx = 3;
        ok = 0;
    }
    int r = (ok != 0) ? arr[idx] : arr[idx] + 5;
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, idx);
}
/* PROG-END id=5 */

/* PROG-BEGIN id=6 name=slevel_split_merge_arith */
/* GROUP slevel_partitioning */
/* IN x 0 3 */
/* OBS r int */
static void prog_6(int x)
{
    int t = 0;
    int m = 0;
    if (x == 0) {
        t = 100;
        m = 10;
    } else if (x == 1) {
        t = 200;
        m = 20;
    } else if (x == 2) {
        t = 300;
        m = 30;
    } else {
        t = 400;
        m = 40;
    }
    int r = t / m;
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=6 */

/* PROG-BEGIN id=7 name=slevel_redundant_guard */
/* GROUP slevel_partitioning */
/* IN x -20 20 */
/* IN c 0 1 */
/* OBS b int */
static void prog_7(int x, int c)
{
    int a, b;
    if (c != 0) {
        a = x + 5;
    } else {
        a = 5 - x;
    }
    if (c != 0) {
        b = a - x;
    } else {
        b = a + x;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, b);
}
/* PROG-END id=7 */

/* PROG-BEGIN id=8 name=slevel_state_diamond */
/* GROUP slevel_partitioning */
/* IN p 0 1 */
/* IN q 0 1 */
/* OBS r int */
static void prog_8(int p, int q)
{
    int u = 0, v = 0;
    if (p != 0) {
        u = 4;
        v = 12;
    } else {
        u = 2;
        v = 6;
    }
    if (q != 0) {
        u += 1;
        v += 3;
    }
    int r = v - 3 * u;
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=8 */

/* =========================================================================
   Group 2: Automatic loop unrolling (ids 9..18)
   ========================================================================= */

/* PROG-BEGIN id=9 name=unroll_const_up */
/* GROUP auto_loop_unroll */
/* IN x 0 5 */
/* OBS s int */
/* OBS i int */
static void prog_9(int x)
{
    int s = x;
    int i;
    for (i = 0; i < 10; i++) {
        s += i;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, i);
}
/* PROG-END id=9 */

/* PROG-BEGIN id=10 name=unroll_const_down */
/* GROUP auto_loop_unroll */
/* IN x 0 4 */
/* OBS s int */
/* OBS i int */
static void prog_10(int x)
{
    int s = x;
    int i;
    for (i = 12; i > 0; i -= 2) {
        s += i;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, i);
}
/* PROG-END id=10 */

/* PROG-BEGIN id=11 name=unroll_nonunit_step */
/* GROUP auto_loop_unroll */
/* IN x 0 3 */
/* OBS s int */
/* OBS i int */
static void prog_11(int x)
{
    int s = x;
    int i;
    for (i = 1; i <= 15; i += 3) {
        s += i * 2;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, i);
}
/* PROG-END id=11 */

/* PROG-BEGIN id=12 name=unroll_parametric_bound */
/* GROUP auto_loop_unroll */
/* IN n 0 8 */
/* OBS s int */
/* OBS i int */
static void prog_12(int n)
{
    int s = 0;
    int i;
    for (i = 0; i < n; i++) {
        s += i + 1;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, i);
}
/* PROG-END id=12 */

/* PROG-BEGIN id=13 name=unroll_early_break */
/* GROUP auto_loop_unroll */
/* IN x 0 20 */
/* OBS s int */
/* OBS i int */
static void prog_13(int x)
{
    int s = 0;
    int i;
    for (i = 0; i < 16; i++) {
        if (i == x) {
            break;
        }
        s += 1;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, i);
}
/* PROG-END id=13 */

/* PROG-BEGIN id=14 name=unroll_early_continue */
/* GROUP auto_loop_unroll */
/* IN x 0 3 */
/* OBS s int */
/* OBS i int */
static void prog_14(int x)
{
    int s = x;
    int i;
    for (i = 0; i < 12; i++) {
        if ((i & 1) == 0) {
            continue;
        }
        s += i;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, i);
}
/* PROG-END id=14 */

/* PROG-BEGIN id=15 name=unroll_early_goto */
/* GROUP auto_loop_unroll */
/* IN x 0 12 */
/* OBS s int */
/* OBS hit int */
static void prog_15(int x)
{
    int s = 0;
    int hit = 0;
    int i;
    for (i = 0; i < 10; i++) {
        if (i == x) {
            hit = 1;
            goto exit_loop;
        }
        s += i;
    }
exit_loop:
    ;
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, hit);
}
/* PROG-END id=15 */

/* PROG-BEGIN id=16 name=unroll_nested_2d */
/* GROUP auto_loop_unroll */
/* IN x 0 3 */
/* OBS s int */
static void prog_16(int x)
{
    int s = x;
    int i, j;
    for (i = 0; i < 4; i++) {
        for (j = 0; j < 5; j++) {
            s += i * 5 + j;
        }
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
}
/* PROG-END id=16 */

/* PROG-BEGIN id=17 name=unroll_array_init */
/* GROUP auto_loop_unroll */
/* IN x 0 5 */
/* IN idx 0 7 */
/* OBS r int */
/* OBS sum int */
static void prog_17(int x, int idx)
{
    int a[8];
    int i;
    int sum = 0;
    for (i = 0; i < 8; i++) {
        a[i] = i + x;
    }
    for (i = 0; i < 8; i++) {
        sum += a[i];
    }
    int r = a[idx];
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, sum);
}
/* PROG-END id=17 */

/* PROG-BEGIN id=18 name=unroll_do_while */
/* GROUP auto_loop_unroll */
/* IN x 0 4 */
/* OBS s int */
/* OBS i int */
static void prog_18(int x)
{
    int s = x;
    int i = 0;
    do {
        s += i;
        i++;
    } while (i < 7);
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, i);
}
/* PROG-END id=18 */

/* =========================================================================
   Group 3: Loop unroll edge cases & hazard guards (ids 19..25)
   ========================================================================= */

/* PROG-BEGIN id=19 name=hazard_unsigned_wrap_step */
/* GROUP unroll_hazards */
/* IN x 0 4 */
/* OBS u uint */
/* OBS k uint */
static void prog_19(int x)
{
    unsigned int u = (unsigned int)x;
    unsigned int k;
    for (k = 0u; k < 6u; k++) {
        u += 0x40000000u;
    }
    /* EPILOGUE */
    OBSERVE_UINT(0, u);
    OBSERVE_UINT(1, k);
}
/* PROG-END id=19 */

/* PROG-BEGIN id=20 name=hazard_unsigned_countdown */
/* GROUP unroll_hazards */
/* IN n 0 10 */
/* OBS s int */
/* OBS rem uint */
static void prog_20(int n)
{
    unsigned int i = (unsigned int)n;
    int s = 0;
    while (i > 0u) {
        i--;
        s += (int)i;
    }
    unsigned int rem = i;
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_UINT(1, rem);
}
/* PROG-END id=20 */

/* PROG-BEGIN id=21 name=hazard_aliased_counter */
/* GROUP unroll_hazards */
/* IN x 0 4 */
/* OBS s int */
/* OBS i int */
static void prog_21(int x)
{
    int i = 0;
    int *p = &i;
    int s = x;
    while (i < 10) {
        s += i;
        *p += 2;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, i);
}
/* PROG-END id=21 */

/* PROG-BEGIN id=22 name=hazard_cond_counter_bump */
/* GROUP unroll_hazards */
/* IN x 0 9 */
/* OBS s int */
/* OBS i int */
static void prog_22(int x)
{
    int i = 0;
    int s = 0;
    while (i < 10) {
        s += i;
        if (i == x) {
            i += 3;
        } else {
            i += 1;
        }
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, i);
}
/* PROG-END id=22 */

/* PROG-BEGIN id=23 name=hazard_volatile_read_body */
/* GROUP unroll_hazards */
/* IN x 0 10 */
/* OBS s int */
/* OBS i int */
static void prog_23(int x)
{
    volatile int v = x;
    int s = 0;
    int i;
    for (i = 0; i < 5; i++) {
        int t = v;
        if (t >= 0 && t <= 10) {
            s += t;
        }
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, i);
}
/* PROG-END id=23 */

/* PROG-BEGIN id=24 name=hazard_switch_in_loop */
/* GROUP unroll_hazards */
/* IN x 0 3 */
/* OBS s int */
static void prog_24(int x)
{
    int s = x;
    int i;
    for (i = 0; i < 6; i++) {
        switch (i % 3) {
        case 0:
            s += 1;
            break;
        case 1:
            s += 2;
            /* fallthrough */
        case 2:
            s += 4;
            break;
        default:
            break;
        }
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
}
/* PROG-END id=24 */

/* PROG-BEGIN id=25 name=hazard_nested_break_inner */
/* GROUP unroll_hazards */
/* IN lim 0 5 */
/* OBS s int */
/* OBS outer int */
static void prog_25(int lim)
{
    int s = 0;
    int outer = 0;
    int i, j;
    for (i = 0; i < 5; i++) {
        for (j = 0; j < 6; j++) {
            if (j == lim) {
                break;
            }
            s += 1;
        }
        outer += 1;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, outer);
}
/* PROG-END id=25 */

/* =========================================================================
   Group 4: Return-value splitting (ids 26..31)
   ========================================================================= */

/* PROG-BEGIN id=26 name=split_ret_bool_status */
/* GROUP split_return */
/* IN x -5 5 */
/* OBS r int */
/* OBS ok int */
static void prog_26(int x)
{
    int res = 0;
    int ok = helper_try_compute(x, &res);
    int r;
    if (ok != 0) {
        r = res;
    } else {
        r = -1;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, ok);
}
/* PROG-END id=26 */

/* PROG-BEGIN id=27 name=split_ret_enum_code */
/* GROUP split_return */
/* IN x -4 4 */
/* OBS r int */
/* OBS code int */
static void prog_27(int x)
{
    int out = 0;
    int code = helper_classify(x, &out);
    int r;
    if (code < 0) {
        r = out + 100;
    } else if (code == 0) {
        r = out;
    } else {
        r = out + 200;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, code);
}
/* PROG-END id=27 */

/* PROG-BEGIN id=28 name=split_ret_null_ptr */
/* GROUP split_return */
/* IN idx -2 6 */
/* OBS r int */
static void prog_28(int idx)
{
    int buf[4] = { 11, 22, 33, 44 };
    const int *p = helper_lookup(buf, 4, idx);
    int r;
    if (p != (const int *)0) {
        r = *p;
    } else {
        r = -1;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=28 */

/* PROG-BEGIN id=29 name=split_ret_struct_flag */
/* GROUP split_return */
/* IN x 0 10 */
/* OBS r int */
/* OBS ok int */
static void prog_29(int x)
{
    struct SplitRes sr = helper_struct_ret(x);
    int ok = sr.ok;
    int r = (ok != 0) ? sr.val : -1;
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, ok);
}
/* PROG-END id=29 */

/* PROG-BEGIN id=30 name=split_ret_float_tag */
/* GROUP split_return */
/* IN x -3 6 */
/* OBS r double */
/* OBS ok int */
static void prog_30(int x)
{
    double out = 0.0;
    int ok = helper_float_try(x, &out);
    double r;
    if (ok != 0) {
        r = out;
    } else {
        r = -1.0;
    }
    /* EPILOGUE */
    OBSERVE_FLT(0, r);
    OBSERVE_INT(1, ok);
}
/* PROG-END id=30 */

/* PROG-BEGIN id=31 name=split_ret_chain */
/* GROUP split_return */
/* IN x -3 3 */
/* IN y -3 3 */
/* OBS r int */
static void prog_31(int x, int y)
{
    int a = 0, b = 0;
    int ok1 = helper_try_compute(x, &a);
    int ok2 = helper_try_compute(y, &b);
    int r;
    if (ok1 != 0 && ok2 != 0) {
        r = a + b;
    } else if (ok1 != 0) {
        r = a;
    } else if (ok2 != 0) {
        r = b;
    } else {
        r = 0;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=31 */

/* =========================================================================
   Group 5: Bourdoncle WTO widening delay, period & hints (ids 32..37)
   ========================================================================= */

/* PROG-BEGIN id=32 name=wto_delay_converge */
/* GROUP wto_widening */
/* IN x 0 4 */
/* OBS i int */
/* OBS s int */
static void prog_32(int x)
{
    int i = 0;
    int s = x;
    while (i < 5) {
        s += 2;
        i++;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, i);
    OBSERVE_INT(1, s);
}
/* PROG-END id=32 */

/* PROG-BEGIN id=33 name=wto_period_step */
/* GROUP wto_widening */
/* IN x 0 3 */
/* OBS i int */
/* OBS s int */
static void prog_33(int x)
{
    int i = 0;
    int s = x;
    while (i < 40) {
        s += 1;
        i++;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, i);
    OBSERVE_INT(1, s);
}
/* PROG-END id=33 */

/* PROG-BEGIN id=34 name=wto_nested_heads */
/* GROUP wto_widening */
/* IN n 0 15 */
/* OBS s int */
/* OBS i int */
static void prog_34(int n)
{
    int s = 0;
    int i, j;
    for (i = 0; i < n; i++) {
        for (j = 0; j < i; j++) {
            s += 1;
        }
    }
    /* EPILOGUE */
    OBSERVE_INT(0, s);
    OBSERVE_INT(1, i);
}
/* PROG-END id=34 */

/* PROG-BEGIN id=35 name=wto_two_phase_loop */
/* GROUP wto_widening */
/* IN x 0 2 */
/* OBS a int */
/* OBS b int */
static void prog_35(int x)
{
    int a = x;
    int b = 0;
    int i;
    for (i = 0; i < 20; i++) {
        if (i < 10) {
            a += 1;
        } else {
            b += 1;
        }
    }
    /* EPILOGUE */
    OBSERVE_INT(0, a);
    OBSERVE_INT(1, b);
}
/* PROG-END id=35 */

/* PROG-BEGIN id=36 name=wto_merge_after_loop */
/* GROUP wto_widening */
/* IN x 0 3 */
/* OBS even_c int */
/* OBS odd_c int */
static void prog_36(int x)
{
    int even_c = 0;
    int odd_c = 0;
    int i;
    for (i = 0; i < 16; i++) {
        if (((i + x) & 1) == 0) {
            even_c += 1;
        } else {
            odd_c += 1;
        }
    }
    /* EPILOGUE */
    OBSERVE_INT(0, even_c);
    OBSERVE_INT(1, odd_c);
}
/* PROG-END id=36 */

/* PROG-BEGIN id=37 name=wto_decreasing_narrow */
/* GROUP wto_widening */
/* IN n 10 50 */
/* OBS i int */
/* OBS steps int */
static void prog_37(int n)
{
    int i = n;
    int steps = 0;
    while (i > 0) {
        i--;
        steps++;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, i);
    OBSERVE_INT(1, steps);
}
/* PROG-END id=37 */

/* =========================================================================
   Group 6: Multi-domain + partitioning interactions (ids 38..40)
   ========================================================================= */

/* PROG-BEGIN id=38 name=multi_oct_slevel */
/* GROUP multidomain_partition */
/* IN x 0 10 */
/* IN c 0 1 */
/* OBS d int */
static void prog_38(int x, int c)
{
    int y;
    if (c != 0) {
        y = x + 5;
    } else {
        y = x + 5;
    }
    int i;
    for (i = 0; i < 6; i++) {
        x += 1;
        y += 1;
    }
    int d = y - x;
    /* EPILOGUE */
    OBSERVE_INT(0, d);
}
/* PROG-END id=38 */

/* PROG-BEGIN id=39 name=multi_gauges_unroll */
/* GROUP multidomain_partition */
/* IN x 0 5 */
/* OBS a int */
/* OBS b int */
static void prog_39(int x)
{
    int a = x;
    int b = 0;
    int i;
    for (i = 0; i < 20; i++) {
        a += 2;
        b += 3;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, a);
    OBSERVE_INT(1, b);
}
/* PROG-END id=39 */

/* PROG-BEGIN id=40 name=multi_sym_locs_split */
/* GROUP multidomain_partition */
/* IN x -10 10 */
/* IN k 0 3 */
/* IN c 0 1 */
/* OBS d int */
static void prog_40(int x, int k, int c)
{
    int a[4] = { 0, 0, 0, 0 };
    a[k] = x;
    int y;
    if (c != 0) {
        y = a[k];
    } else {
        y = x;
    }
    int d = y - x;
    /* EPILOGUE */
    OBSERVE_INT(0, d);
}
/* PROG-END id=40 */

/* =========================================================================
   Concrete Driver
   ========================================================================= */

#include <stdio.h>
#include <string.h>

enum { P_I = 0, P_U = 1, P_F = 2 };
enum { K_INT = 0, K_UINT = 1, K_LONG = 2, K_ULONG = 3, K_FLOAT = 4, K_DOUBLE = 5 };

typedef struct {
    long long i;
    unsigned long long u;
    double d;
    int special;
} arg_t;

typedef struct {
    int kind;
    long long lo;
    long long hi;
    int specials;
} param_desc_t;

typedef struct {
    const char *name;
    int kind;
} obs_desc_t;

typedef struct {
    int id;
    int nparams;
    param_desc_t params[MAXP];
    int nobs;
    obs_desc_t obs[MAXO];
    void (*call)(const arg_t *);
} prog_desc_t;

static void call_1(const arg_t *a) { prog_1((int)a[0].i); }
static void call_2(const arg_t *a) { prog_2((int)a[0].i); }
static void call_3(const arg_t *a) { prog_3((int)a[0].i); }
static void call_4(const arg_t *a) { prog_4((int)a[0].i, (int)a[1].i, (int)a[2].i); }
static void call_5(const arg_t *a) { prog_5((int)a[0].i); }
static void call_6(const arg_t *a) { prog_6((int)a[0].i); }
static void call_7(const arg_t *a) { prog_7((int)a[0].i, (int)a[1].i); }
static void call_8(const arg_t *a) { prog_8((int)a[0].i, (int)a[1].i); }
static void call_9(const arg_t *a) { prog_9((int)a[0].i); }
static void call_10(const arg_t *a) { prog_10((int)a[0].i); }
static void call_11(const arg_t *a) { prog_11((int)a[0].i); }
static void call_12(const arg_t *a) { prog_12((int)a[0].i); }
static void call_13(const arg_t *a) { prog_13((int)a[0].i); }
static void call_14(const arg_t *a) { prog_14((int)a[0].i); }
static void call_15(const arg_t *a) { prog_15((int)a[0].i); }
static void call_16(const arg_t *a) { prog_16((int)a[0].i); }
static void call_17(const arg_t *a) { prog_17((int)a[0].i, (int)a[1].i); }
static void call_18(const arg_t *a) { prog_18((int)a[0].i); }
static void call_19(const arg_t *a) { prog_19((int)a[0].i); }
static void call_20(const arg_t *a) { prog_20((int)a[0].i); }
static void call_21(const arg_t *a) { prog_21((int)a[0].i); }
static void call_22(const arg_t *a) { prog_22((int)a[0].i); }
static void call_23(const arg_t *a) { prog_23((int)a[0].i); }
static void call_24(const arg_t *a) { prog_24((int)a[0].i); }
static void call_25(const arg_t *a) { prog_25((int)a[0].i); }
static void call_26(const arg_t *a) { prog_26((int)a[0].i); }
static void call_27(const arg_t *a) { prog_27((int)a[0].i); }
static void call_28(const arg_t *a) { prog_28((int)a[0].i); }
static void call_29(const arg_t *a) { prog_29((int)a[0].i); }
static void call_30(const arg_t *a) { prog_30((int)a[0].i); }
static void call_31(const arg_t *a) { prog_31((int)a[0].i, (int)a[1].i); }
static void call_32(const arg_t *a) { prog_32((int)a[0].i); }
static void call_33(const arg_t *a) { prog_33((int)a[0].i); }
static void call_34(const arg_t *a) { prog_34((int)a[0].i); }
static void call_35(const arg_t *a) { prog_35((int)a[0].i); }
static void call_36(const arg_t *a) { prog_36((int)a[0].i); }
static void call_37(const arg_t *a) { prog_37((int)a[0].i); }
static void call_38(const arg_t *a) { prog_38((int)a[0].i, (int)a[1].i); }
static void call_39(const arg_t *a) { prog_39((int)a[0].i); }
static void call_40(const arg_t *a) { prog_40((int)a[0].i, (int)a[1].i, (int)a[2].i); }

static const prog_desc_t pdesc_1 = { 1, 1, { { P_I, -10, 10, 0 } }, 2, { { "r", K_INT }, { "y", K_INT } }, call_1 };
static const prog_desc_t pdesc_2 = { 2, 1, { { P_I, 0, 2, 0 } }, 1, { { "r", K_INT } }, call_2 };
static const prog_desc_t pdesc_3 = { 3, 1, { { P_I, -5, 5, 0 } }, 2, { { "v", K_INT }, { "d", K_INT } }, call_3 };
static const prog_desc_t pdesc_4 = { 4, 3, { { P_I, 0, 1, 0 }, { P_I, 0, 1, 0 }, { P_I, 0, 1, 0 } }, 2, { { "r", K_INT }, { "tag", K_INT } }, call_4 };
static const prog_desc_t pdesc_5 = { 5, 1, { { P_I, 0, 7, 0 } }, 2, { { "r", K_INT }, { "idx", K_INT } }, call_5 };
static const prog_desc_t pdesc_6 = { 6, 1, { { P_I, 0, 3, 0 } }, 1, { { "r", K_INT } }, call_6 };
static const prog_desc_t pdesc_7 = { 7, 2, { { P_I, -20, 20, 0 }, { P_I, 0, 1, 0 } }, 1, { { "b", K_INT } }, call_7 };
static const prog_desc_t pdesc_8 = { 8, 2, { { P_I, 0, 1, 0 }, { P_I, 0, 1, 0 } }, 1, { { "r", K_INT } }, call_8 };
static const prog_desc_t pdesc_9 = { 9, 1, { { P_I, 0, 5, 0 } }, 2, { { "s", K_INT }, { "i", K_INT } }, call_9 };
static const prog_desc_t pdesc_10 = { 10, 1, { { P_I, 0, 4, 0 } }, 2, { { "s", K_INT }, { "i", K_INT } }, call_10 };
static const prog_desc_t pdesc_11 = { 11, 1, { { P_I, 0, 3, 0 } }, 2, { { "s", K_INT }, { "i", K_INT } }, call_11 };
static const prog_desc_t pdesc_12 = { 12, 1, { { P_I, 0, 8, 0 } }, 2, { { "s", K_INT }, { "i", K_INT } }, call_12 };
static const prog_desc_t pdesc_13 = { 13, 1, { { P_I, 0, 20, 0 } }, 2, { { "s", K_INT }, { "i", K_INT } }, call_13 };
static const prog_desc_t pdesc_14 = { 14, 1, { { P_I, 0, 3, 0 } }, 2, { { "s", K_INT }, { "i", K_INT } }, call_14 };
static const prog_desc_t pdesc_15 = { 15, 1, { { P_I, 0, 12, 0 } }, 2, { { "s", K_INT }, { "hit", K_INT } }, call_15 };
static const prog_desc_t pdesc_16 = { 16, 1, { { P_I, 0, 3, 0 } }, 1, { { "s", K_INT } }, call_16 };
static const prog_desc_t pdesc_17 = { 17, 2, { { P_I, 0, 5, 0 }, { P_I, 0, 7, 0 } }, 2, { { "r", K_INT }, { "sum", K_INT } }, call_17 };
static const prog_desc_t pdesc_18 = { 18, 1, { { P_I, 0, 4, 0 } }, 2, { { "s", K_INT }, { "i", K_INT } }, call_18 };
static const prog_desc_t pdesc_19 = { 19, 1, { { P_I, 0, 4, 0 } }, 2, { { "u", K_UINT }, { "k", K_UINT } }, call_19 };
static const prog_desc_t pdesc_20 = { 20, 1, { { P_I, 0, 10, 0 } }, 2, { { "s", K_INT }, { "rem", K_UINT } }, call_20 };
static const prog_desc_t pdesc_21 = { 21, 1, { { P_I, 0, 4, 0 } }, 2, { { "s", K_INT }, { "i", K_INT } }, call_21 };
static const prog_desc_t pdesc_22 = { 22, 1, { { P_I, 0, 9, 0 } }, 2, { { "s", K_INT }, { "i", K_INT } }, call_22 };
static const prog_desc_t pdesc_23 = { 23, 1, { { P_I, 0, 10, 0 } }, 2, { { "s", K_INT }, { "i", K_INT } }, call_23 };
static const prog_desc_t pdesc_24 = { 24, 1, { { P_I, 0, 3, 0 } }, 1, { { "s", K_INT } }, call_24 };
static const prog_desc_t pdesc_25 = { 25, 1, { { P_I, 0, 5, 0 } }, 2, { { "s", K_INT }, { "outer", K_INT } }, call_25 };
static const prog_desc_t pdesc_26 = { 26, 1, { { P_I, -5, 5, 0 } }, 2, { { "r", K_INT }, { "ok", K_INT } }, call_26 };
static const prog_desc_t pdesc_27 = { 27, 1, { { P_I, -4, 4, 0 } }, 2, { { "r", K_INT }, { "code", K_INT } }, call_27 };
static const prog_desc_t pdesc_28 = { 28, 1, { { P_I, -2, 6, 0 } }, 1, { { "r", K_INT } }, call_28 };
static const prog_desc_t pdesc_29 = { 29, 1, { { P_I, 0, 10, 0 } }, 2, { { "r", K_INT }, { "ok", K_INT } }, call_29 };
static const prog_desc_t pdesc_30 = { 30, 1, { { P_I, -3, 6, 0 } }, 2, { { "r", K_DOUBLE }, { "ok", K_INT } }, call_30 };
static const prog_desc_t pdesc_31 = { 31, 2, { { P_I, -3, 3, 0 }, { P_I, -3, 3, 0 } }, 1, { { "r", K_INT } }, call_31 };
static const prog_desc_t pdesc_32 = { 32, 1, { { P_I, 0, 4, 0 } }, 2, { { "i", K_INT }, { "s", K_INT } }, call_32 };
static const prog_desc_t pdesc_33 = { 33, 1, { { P_I, 0, 3, 0 } }, 2, { { "i", K_INT }, { "s", K_INT } }, call_33 };
static const prog_desc_t pdesc_34 = { 34, 1, { { P_I, 0, 15, 0 } }, 2, { { "s", K_INT }, { "i", K_INT } }, call_34 };
static const prog_desc_t pdesc_35 = { 35, 1, { { P_I, 0, 2, 0 } }, 2, { { "a", K_INT }, { "b", K_INT } }, call_35 };
static const prog_desc_t pdesc_36 = { 36, 1, { { P_I, 0, 3, 0 } }, 2, { { "even_c", K_INT }, { "odd_c", K_INT } }, call_36 };
static const prog_desc_t pdesc_37 = { 37, 1, { { P_I, 10, 50, 0 } }, 2, { { "i", K_INT }, { "steps", K_INT } }, call_37 };
static const prog_desc_t pdesc_38 = { 38, 2, { { P_I, 0, 10, 0 }, { P_I, 0, 1, 0 } }, 1, { { "d", K_INT } }, call_38 };
static const prog_desc_t pdesc_39 = { 39, 1, { { P_I, 0, 5, 0 } }, 2, { { "a", K_INT }, { "b", K_INT } }, call_39 };
static const prog_desc_t pdesc_40 = { 40, 3, { { P_I, -10, 10, 0 }, { P_I, 0, 3, 0 }, { P_I, 0, 1, 0 } }, 1, { { "d", K_INT } }, call_40 };

static const prog_desc_t *const all_progs[] = {
    &pdesc_1, &pdesc_2, &pdesc_3, &pdesc_4, &pdesc_5,
    &pdesc_6, &pdesc_7, &pdesc_8, &pdesc_9, &pdesc_10,
    &pdesc_11, &pdesc_12, &pdesc_13, &pdesc_14, &pdesc_15,
    &pdesc_16, &pdesc_17, &pdesc_18, &pdesc_19, &pdesc_20,
    &pdesc_21, &pdesc_22, &pdesc_23, &pdesc_24, &pdesc_25,
    &pdesc_26, &pdesc_27, &pdesc_28, &pdesc_29, &pdesc_30,
    &pdesc_31, &pdesc_32, &pdesc_33, &pdesc_34, &pdesc_35,
    &pdesc_36, &pdesc_37, &pdesc_38, &pdesc_39, &pdesc_40
};

#define MAXC 280
#define TUPLE_CAP 400UL
#define RANDOM_TUPLES 200

static arg_t cand[MAXP][MAXC];
static int ncand[MAXP];
static int hi_index[MAXP];
static unsigned long long lcg_state;
static int g_fail;

static unsigned long long lcg32(void)
{
    lcg_state = lcg_state * 6364136223846793005ULL + 1442695040888963407ULL;
    return (lcg_state >> 32) & 0xFFFFFFFFULL;
}

static unsigned long long bits_of_double(double d)
{
    unsigned long long u;
    if (d != d) {
        return 0x7ff8000000000000ULL;
    }
    memcpy(&u, &d, sizeof u);
    return u;
}

static double double_of_bits(unsigned long long u)
{
    double d;
    memcpy(&d, &u, sizeof d);
    return d;
}

static void add_cand_int(int k, int kind, long long v)
{
    int i;
    if (ncand[k] >= MAXC) {
        return;
    }
    for (i = 0; i < ncand[k]; i++) {
        if (cand[k][i].special == 0 && cand[k][i].i == v) {
            return;
        }
    }
    cand[k][ncand[k]].i = v;
    cand[k][ncand[k]].u = (kind == P_U) ? (unsigned long long)v : 0ULL;
    cand[k][ncand[k]].d = (double)v;
    cand[k][ncand[k]].special = 0;
    ncand[k]++;
}

static void build_cands(const param_desc_t *p, int k, unsigned long long exhaustive, int nsamples)
{
    unsigned long long span = (unsigned long long)(p->hi - p->lo);
    ncand[k] = 0;
    if (span <= exhaustive) {
        unsigned long long off;
        for (off = 0ULL; off <= span; off++) {
            add_cand_int(k, p->kind, p->lo + (long long)off);
        }
        hi_index[k] = ncand[k] - 1;
    } else {
        int s;
        add_cand_int(k, p->kind, p->lo);
        add_cand_int(k, p->kind, p->hi);
        hi_index[k] = ncand[k] - 1;
        if (p->lo < 0 && p->hi > 0) {
            add_cand_int(k, p->kind, 0);
            add_cand_int(k, p->kind, -1);
            add_cand_int(k, p->kind, 1);
        }
        for (s = 0; s < nsamples; s++) {
            unsigned long long r = lcg32() | (lcg32() << 32);
            long long v = p->lo + (long long)(r % (span + 1ULL));
            add_cand_int(k, p->kind, v);
        }
    }
    if (p->kind == P_F && p->specials != 0) {
        static const unsigned long long sp[5] = {
            0x0000000000000000ULL,
            0x8000000000000000ULL,
            0x7ff0000000000000ULL,
            0xfff0000000000000ULL,
            0x7ff8000000000000ULL
        };
        int i;
        for (i = 0; i < 5 && ncand[k] < MAXC; i++) {
            cand[k][ncand[k]].i = 0;
            cand[k][ncand[k]].u = 0ULL;
            cand[k][ncand[k]].d = double_of_bits(sp[i]);
            cand[k][ncand[k]].special = 1;
            ncand[k]++;
        }
    }
}

static void check_kind(const prog_desc_t *pd, int j)
{
    int kind = pd->obs[j].kind;
    unsigned long long b = g_obs_int[j];
    double d = g_obs_flt[j];
    int ok = 1;
    if (kind == K_FLOAT || kind == K_DOUBLE) {
        if (g_obs_tag[j] != 2) {
            ok = 0;
        } else if (kind == K_FLOAT && d == d && (double)(float)d != d) {
            ok = 0;
        }
    } else {
        if (g_obs_tag[j] != 1) {
            ok = 0;
        } else if (kind == K_INT && b + 0x80000000ULL > 0xFFFFFFFFULL) {
            ok = 0;
        } else if (kind == K_UINT && b > 0xFFFFFFFFULL) {
            ok = 0;
        }
    }
    if (!ok) {
        fprintf(stderr, "FAIL: program %d slot %d does not fit its declared kind\n", pd->id, j);
        g_fail = 1;
    }
}

static void run_one(const prog_desc_t *pd, const arg_t *args)
{
    int j;
    for (j = 0; j < MAXO; j++) {
        g_obs_tag[j] = 0;
        g_obs_int[j] = 0ULL;
        g_obs_flt[j] = 0.0;
    }
    pd->call(args);
    printf("R %d", pd->id);
    for (j = 0; j < pd->nparams; j++) {
        const param_desc_t *p = &pd->params[j];
        if (p->kind == P_U) {
            printf(" %llu", args[j].u);
        } else if (p->kind == P_F && args[j].special != 0) {
            printf(" 0x%016llx", bits_of_double(args[j].d));
        } else {
            printf(" %lld", args[j].i);
        }
    }
    printf(" |");
    for (j = 0; j < MAXO; j++) {
        if (j < pd->nobs) {
            check_kind(pd, j);
            if (pd->obs[j].kind == K_FLOAT || pd->obs[j].kind == K_DOUBLE) {
                printf(" %s=%016llx", pd->obs[j].name, bits_of_double(g_obs_flt[j]));
            } else {
                printf(" %s=%016llx", pd->obs[j].name, g_obs_int[j]);
            }
        } else if (g_obs_tag[j] != 0) {
            fprintf(stderr, "FAIL: program %d stored undeclared slot %d\n", pd->id, j);
            g_fail = 1;
        }
    }
    printf("\n");
}

static unsigned long run_prog(const prog_desc_t *pd)
{
    int np = pd->nparams;
    unsigned long long exhaustive;
    int nsamples;
    unsigned long product = 1UL;
    unsigned long full = 1UL;
    unsigned long runs = 0UL;
    int idx[MAXP];
    arg_t args[MAXP];
    int k;
    if (np < 1 || np > MAXP || pd->nobs < 1 || pd->nobs > MAXO) {
        fprintf(stderr, "FAIL: program %d has a bad table row\n", pd->id);
        g_fail = 1;
        return 0UL;
    }
    lcg_state = 0x9e3779b97f4a7c15ULL ^ ((unsigned long long)pd->id * 0x100000001b3ULL);
    for (k = 0; k < np; k++) {
        unsigned long long span = (unsigned long long)(pd->params[k].hi - pd->params[k].lo);
        if (span >= 256ULL || full > TUPLE_CAP) {
            full = TUPLE_CAP + 1UL;
        } else {
            full *= (unsigned long)span + 1UL + (pd->params[k].specials != 0 ? 5UL : 0UL);
        }
    }
    if (np == 1 || full <= TUPLE_CAP) {
        exhaustive = 256ULL;
        nsamples = 200;
    } else if (np == 2) {
        exhaustive = 20ULL;
        nsamples = 13;
    } else {
        exhaustive = 8ULL;
        nsamples = 5;
    }
    for (k = 0; k < np; k++) {
        build_cands(&pd->params[k], k, exhaustive, nsamples);
        product *= (unsigned long)ncand[k];
        idx[k] = 0;
    }
    if (product <= TUPLE_CAP) {
        while (1) {
            for (k = 0; k < np; k++) {
                args[k] = cand[k][idx[k]];
            }
            run_one(pd, args);
            runs++;
            k = np - 1;
            while (k >= 0) {
                idx[k]++;
                if (idx[k] < ncand[k]) {
                    break;
                }
                idx[k] = 0;
                k--;
            }
            if (k < 0) {
                break;
            }
        }
    } else {
        unsigned long c;
        int t;
        for (c = 0UL; c < (1UL << np); c++) {
            for (k = 0; k < np; k++) {
                if (((c >> k) & 1UL) != 0UL) {
                    args[k] = cand[k][hi_index[k]];
                } else {
                    args[k] = cand[k][0];
                }
            }
            run_one(pd, args);
            runs++;
        }
        for (t = 0; t < RANDOM_TUPLES; t++) {
            for (k = 0; k < np; k++) {
                unsigned long long r = lcg32();
                args[k] = cand[k][r % (unsigned long long)ncand[k]];
            }
            run_one(pd, args);
            runs++;
        }
    }
    return runs;
}

int main(void)
{
    unsigned long total = 0UL;
    size_t k;
    for (k = 0; k < sizeof all_progs / sizeof all_progs[0]; k++) {
        if (all_progs[k]->id != (int)k + 1) {
            fprintf(stderr, "FAIL: program ids are not consecutive at index %lu\n", (unsigned long)k);
            g_fail = 1;
        }
        total += run_prog(all_progs[k]);
    }
    printf("TOTAL %lu\n", total);
    if (g_fail != 0) {
        return 2;
    }
    return 0;
}
