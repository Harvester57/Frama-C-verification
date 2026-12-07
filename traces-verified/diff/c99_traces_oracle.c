/* Real C99 concrete execution-trace oracle for Traces_core verification.

   Purpose
   -------
   This file holds 40 strictly UB-free C99 programs exercising the "traces"
   abstract domain of Frama-C Eva (-eva-domains traces):
     - branches (if/else, one-sided if, nested conditionals, else-if chains,
       sequential diamonds, short-circuit &&/||),
     - switch statements (basic, fallthrough, switch inside loop),
     - loops (for, while, do-while, 0-trip, nested rectangular/triangular,
       early break, continue, nested break),
     - goto control flow (forward skip, backward unstructured loop, cleanup),
     - interprocedural calls (single, chained, in branch, in loop, early return),
     - function pointers (2-way dispatch, 3-way table, reassigned in loop),
     - recursion (direct countdown, branching recursion, mutual recursion),
     - Mem_exec-replayed repeated calls (pure, marked, post-branch, in-loop,
       multi-argument cache reuse),
     - combined control-flow patterns.

   Every concrete execution logs its exact sequence of TRACE_MARK(tag) events.
   Any sound trace abstraction (both live Frama-C -eva-domains traces and
   extracted Traces_core_rocq) MUST accept every concrete execution trace
   produced across all tested inputs.

   Build contract:
   - gcc and clang, -std=c99 -O2 / -O0 -Wall -Wextra -Werror
   - clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined
     -fno-sanitize-recover=all
   - All five binaries print byte-identical output with zero sanitizer errors.
   - No arguments, no external input, no environment dependence, no pointer
     address printed.

   Program grammar (parsed by diff_probe.ml)
   -----------------------------------------
     / * HELPERS-BEGIN * / ... / * HELPERS-END * /
     / * PROG-BEGIN id=<n> name=<ident> category=<cat> * /
     / * IN <param> <lo> <hi> * /
     static int prog_<n>(...) { ... TRACE_MARK(tag); ... }
     / * PROG-END id=<n> * /

   Output format
   -------------
     T <id> <in0,in1,...> | <ret> | <tag0,tag1,...>
     TOTAL <records>
*/

#include <stdio.h>
#include <stdint.h>

#define MAXP 3
#define TRACE_CAP 256

static int g_trace_buf[TRACE_CAP];
static int g_trace_len = 0;
static int g_trace_overflow = 0;
static int g_tr_mark = 0;

#define TRACE_MARK(tag)                                  \
    do {                                                 \
        g_tr_mark = (tag);                               \
        if (g_trace_len < TRACE_CAP) {                   \
            g_trace_buf[g_trace_len] = (tag);            \
            g_trace_len = g_trace_len + 1;               \
        } else {                                         \
            g_trace_overflow = 1;                        \
        }                                                \
    } while (0)

typedef struct {
    const char *name;
    int lo;
    int hi;
} param_desc_t;

typedef struct {
    int id;
    const char *name;
    const char *category;
    int (*call)(const int *);
    int nparams;
    param_desc_t params[MAXP];
} prog_desc_t;

/* HELPERS-BEGIN */
static int h_branch_helper(int x) {
    TRACE_MARK(9001);
    if (x > 0) {
        TRACE_MARK(9002);
        return x + 10;
    } else {
        TRACE_MARK(9003);
        return x - 10;
    }
}

static int h_inner(int v) {
    TRACE_MARK(9010);
    if ((v & 1) != 0) {
        TRACE_MARK(9011);
        return v * 2 + 1;
    }
    TRACE_MARK(9012);
    return v * 2;
}

static int h_outer(int v) {
    TRACE_MARK(9020);
    int r = h_inner(v + 1);
    TRACE_MARK(9021);
    return r + 3;
}

static int h_left_callee(int x) {
    TRACE_MARK(9030);
    return x + 5;
}

static int h_right_callee(int x) {
    TRACE_MARK(9031);
    return x * 3;
}

static int h_loop_step(int acc, int i) {
    TRACE_MARK(9040);
    if (i == 1) {
        TRACE_MARK(9041);
        return acc + 7;
    }
    TRACE_MARK(9042);
    return acc + i;
}

static int h_early_ret(int x) {
    TRACE_MARK(9050);
    if (x < 0) {
        TRACE_MARK(9051);
        return -1;
    }
    if (x == 0) {
        TRACE_MARK(9052);
        return 0;
    }
    TRACE_MARK(9053);
    return x + 1;
}

static int h_fp_add(int a, int b) {
    TRACE_MARK(9060);
    return a + b;
}

static int h_fp_sub(int a, int b) {
    TRACE_MARK(9061);
    return a - b;
}

static int h_fp_mul(int a, int b) {
    TRACE_MARK(9062);
    return a * b;
}

static int h_rec_down(int n) {
    TRACE_MARK(9070);
    if (n <= 0) {
        TRACE_MARK(9071);
        return 1;
    }
    TRACE_MARK(9072);
    int r = h_rec_down(n - 1);
    TRACE_MARK(9073);
    return r + n;
}

static int h_rec_branch(int n) {
    TRACE_MARK(9080);
    if (n <= 0) {
        TRACE_MARK(9081);
        return 0;
    }
    if ((n & 1) != 0) {
        TRACE_MARK(9082);
        return 1 + h_rec_branch(n - 1);
    } else {
        TRACE_MARK(9083);
        return 2 + h_rec_branch(n - 1);
    }
}

static int h_mut_b(int n);

static int h_mut_a(int n) {
    TRACE_MARK(9090);
    if (n <= 0) {
        TRACE_MARK(9091);
        return 1;
    }
    return h_mut_b(n - 1);
}

static int h_mut_b(int n) {
    TRACE_MARK(9092);
    if (n <= 0) {
        TRACE_MARK(9093);
        return 0;
    }
    return h_mut_a(n - 1);
}

static int h_pure_compute(int x) {
    int y = x * 3 + 2;
    if (y > 5) {
        y = y - 1;
    }
    return y;
}

static int h_marked_cached(int x) {
    TRACE_MARK(9100);
    if (x > 0) {
        TRACE_MARK(9101);
        return x + 4;
    }
    TRACE_MARK(9102);
    return x - 4;
}

static int h_pair_cached(int x, int mode) {
    TRACE_MARK(9110);
    if (mode == 1) {
        TRACE_MARK(9111);
        return x + 1;
    }
    TRACE_MARK(9112);
    return x + 2;
}
/* HELPERS-END */

/* PROG-BEGIN id=1 name=if_else_basic category=branch */
/* IN x -1 1 */
static int prog_1(int x) {
    int r = 0;
    TRACE_MARK(101);
    if (x > 0) {
        TRACE_MARK(102);
        r = x + 1;
    } else {
        TRACE_MARK(103);
        r = x - 1;
    }
    TRACE_MARK(104);
    return r;
}
/* PROG-END id=1 */

/* PROG-BEGIN id=2 name=if_one_sided category=branch */
/* IN x -1 1 */
static int prog_2(int x) {
    int r = 10;
    TRACE_MARK(201);
    if (x > 0) {
        TRACE_MARK(202);
        r = r + x;
    }
    TRACE_MARK(203);
    return r;
}
/* PROG-END id=2 */

/* PROG-BEGIN id=3 name=if_nested_2x2 category=branch */
/* IN x 0 1 */
/* IN y 0 1 */
static int prog_3(int x, int y) {
    int r = 0;
    TRACE_MARK(301);
    if (x > 0) {
        TRACE_MARK(302);
        if (y > 0) {
            TRACE_MARK(303);
            r = 11;
        } else {
            TRACE_MARK(304);
            r = 10;
        }
    } else {
        TRACE_MARK(305);
        if (y > 0) {
            TRACE_MARK(306);
            r = 1;
        } else {
            TRACE_MARK(307);
            r = 0;
        }
    }
    TRACE_MARK(308);
    return r;
}
/* PROG-END id=3 */

/* PROG-BEGIN id=4 name=if_else_chain category=branch */
/* IN x 0 3 */
static int prog_4(int x) {
    int r = 0;
    TRACE_MARK(401);
    if (x == 0) {
        TRACE_MARK(402);
        r = 10;
    } else if (x == 1) {
        TRACE_MARK(403);
        r = 20;
    } else if (x == 2) {
        TRACE_MARK(404);
        r = 30;
    } else {
        TRACE_MARK(405);
        r = 40;
    }
    TRACE_MARK(406);
    return r;
}
/* PROG-END id=4 */

/* PROG-BEGIN id=5 name=if_sequential_diamonds category=branch */
/* IN a 0 1 */
/* IN b 0 1 */
/* IN c 0 1 */
static int prog_5(int a, int b, int c) {
    int r = 0;
    TRACE_MARK(501);
    if (a != 0) {
        TRACE_MARK(502);
        r = r + 1;
    } else {
        TRACE_MARK(503);
        r = r + 2;
    }
    if (b != 0) {
        TRACE_MARK(504);
        r = r + 4;
    } else {
        TRACE_MARK(505);
        r = r + 8;
    }
    if (c != 0) {
        TRACE_MARK(506);
        r = r + 16;
    } else {
        TRACE_MARK(507);
        r = r + 32;
    }
    TRACE_MARK(508);
    return r;
}
/* PROG-END id=5 */

/* PROG-BEGIN id=6 name=short_circuit_and_or category=branch */
/* IN a 0 1 */
/* IN b 0 1 */
static int prog_6(int a, int b) {
    int r = 0;
    TRACE_MARK(601);
    if (a > 0 && b > 0) {
        TRACE_MARK(602);
        r = 1;
    } else if (a > 0 || b > 0) {
        TRACE_MARK(603);
        r = 2;
    } else {
        TRACE_MARK(604);
        r = 3;
    }
    TRACE_MARK(605);
    return r;
}
/* PROG-END id=6 */

/* PROG-BEGIN id=7 name=switch_basic category=switch */
/* IN x 0 4 */
static int prog_7(int x) {
    int r = 0;
    TRACE_MARK(701);
    switch (x) {
    case 0:
        TRACE_MARK(702);
        r = 100;
        break;
    case 1:
        TRACE_MARK(703);
        r = 200;
        break;
    case 2:
        TRACE_MARK(704);
        r = 300;
        break;
    default:
        TRACE_MARK(705);
        r = 400;
        break;
    }
    TRACE_MARK(706);
    return r;
}
/* PROG-END id=7 */

/* PROG-BEGIN id=8 name=switch_fallthrough category=switch */
/* IN x 0 3 */
static int prog_8(int x) {
    int r = 0;
    TRACE_MARK(801);
    switch (x) {
    case 0:
        TRACE_MARK(802);
        r = r + 1;
        /* fallthrough */
    case 1:
        TRACE_MARK(803);
        r = r + 2;
        break;
    case 2:
        TRACE_MARK(804);
        r = r + 4;
        break;
    default:
        TRACE_MARK(805);
        r = r + 8;
        break;
    }
    TRACE_MARK(806);
    return r;
}
/* PROG-END id=8 */

/* PROG-BEGIN id=9 name=switch_in_loop category=switch */
/* IN n 0 3 */
static int prog_9(int n) {
    int acc = 0;
    TRACE_MARK(901);
    for (int i = 0; i < n; i++) {
        TRACE_MARK(902);
        switch (i % 3) {
        case 0:
            TRACE_MARK(903);
            acc = acc + 1;
            break;
        case 1:
            TRACE_MARK(904);
            acc = acc + 2;
            break;
        default:
            TRACE_MARK(905);
            acc = acc + 4;
            break;
        }
    }
    TRACE_MARK(906);
    return acc;
}
/* PROG-END id=9 */

/* PROG-BEGIN id=10 name=for_zero_to_three category=loop */
/* IN n 0 3 */
static int prog_10(int n) {
    int sum = 0;
    TRACE_MARK(1001);
    for (int i = 0; i < n; i++) {
        TRACE_MARK(1002);
        sum = sum + i;
    }
    TRACE_MARK(1003);
    return sum;
}
/* PROG-END id=10 */

/* PROG-BEGIN id=11 name=for_fixed_five category=loop */
/* IN x 0 2 */
static int prog_11(int x) {
    int sum = x;
    TRACE_MARK(1101);
    for (int i = 0; i < 5; i++) {
        TRACE_MARK(1102);
        sum = sum + i;
    }
    TRACE_MARK(1103);
    return sum;
}
/* PROG-END id=11 */

/* PROG-BEGIN id=12 name=for_nested_rect category=loop */
/* IN n 0 2 */
/* IN m 0 2 */
static int prog_12(int n, int m) {
    int sum = 0;
    TRACE_MARK(1201);
    for (int i = 0; i < n; i++) {
        TRACE_MARK(1202);
        for (int j = 0; j < m; j++) {
            TRACE_MARK(1203);
            sum = sum + i + j;
        }
        TRACE_MARK(1204);
    }
    TRACE_MARK(1205);
    return sum;
}
/* PROG-END id=12 */

/* PROG-BEGIN id=13 name=for_nested_tri category=loop */
/* IN n 0 3 */
static int prog_13(int n) {
    int cnt = 0;
    TRACE_MARK(1301);
    for (int i = 0; i < n; i++) {
        TRACE_MARK(1302);
        for (int j = 0; j <= i; j++) {
            TRACE_MARK(1303);
            cnt = cnt + 1;
        }
    }
    TRACE_MARK(1304);
    return cnt;
}
/* PROG-END id=13 */

/* PROG-BEGIN id=14 name=while_basic category=loop */
/* IN n 0 4 */
static int prog_14(int n) {
    int acc = 0;
    int k = n;
    TRACE_MARK(1401);
    while (k > 0) {
        TRACE_MARK(1402);
        acc = acc + k;
        k = k - 1;
    }
    TRACE_MARK(1403);
    return acc;
}
/* PROG-END id=14 */

/* PROG-BEGIN id=15 name=do_while_basic category=loop */
/* IN n 0 3 */
static int prog_15(int n) {
    int acc = 0;
    int k = n;
    TRACE_MARK(1501);
    do {
        TRACE_MARK(1502);
        acc = acc + 1;
        k = k - 1;
    } while (k > 0);
    TRACE_MARK(1503);
    return acc;
}
/* PROG-END id=15 */

/* PROG-BEGIN id=16 name=loop_break_early category=loop */
/* IN stop 0 4 */
static int prog_16(int stop) {
    int acc = 0;
    TRACE_MARK(1601);
    for (int i = 0; i < 4; i++) {
        TRACE_MARK(1602);
        if (i == stop) {
            TRACE_MARK(1603);
            break;
        }
        TRACE_MARK(1604);
        acc = acc + i;
    }
    TRACE_MARK(1605);
    return acc;
}
/* PROG-END id=16 */

/* PROG-BEGIN id=17 name=loop_continue_skip category=loop */
/* IN n 0 4 */
static int prog_17(int n) {
    int acc = 0;
    TRACE_MARK(1701);
    for (int i = 0; i < n; i++) {
        TRACE_MARK(1702);
        if ((i & 1) == 0) {
            TRACE_MARK(1703);
            continue;
        }
        TRACE_MARK(1704);
        acc = acc + i;
    }
    TRACE_MARK(1705);
    return acc;
}
/* PROG-END id=17 */

/* PROG-BEGIN id=18 name=loop_break_and_continue category=loop */
/* IN lim 0 5 */
static int prog_18(int lim) {
    int i = 0;
    int acc = 0;
    TRACE_MARK(1801);
    while (i < 5) {
        TRACE_MARK(1802);
        i = i + 1;
        if (i == 2) {
            TRACE_MARK(1803);
            continue;
        }
        if (i > lim) {
            TRACE_MARK(1804);
            break;
        }
        TRACE_MARK(1805);
        acc = acc + i;
    }
    TRACE_MARK(1806);
    return acc;
}
/* PROG-END id=18 */

/* PROG-BEGIN id=19 name=loop_nested_break category=loop */
/* IN n 0 2 */
/* IN stop 0 2 */
static int prog_19(int n, int stop) {
    int acc = 0;
    TRACE_MARK(1901);
    for (int i = 0; i < n; i++) {
        TRACE_MARK(1902);
        for (int j = 0; j < 3; j++) {
            TRACE_MARK(1903);
            if (j == stop) {
                TRACE_MARK(1904);
                break;
            }
            acc = acc + 1;
        }
        TRACE_MARK(1905);
    }
    TRACE_MARK(1906);
    return acc;
}
/* PROG-END id=19 */

/* PROG-BEGIN id=20 name=goto_forward_skip category=goto */
/* IN flag 0 1 */
static int prog_20(int flag) {
    int r = 1;
    TRACE_MARK(2001);
    if (flag != 0) {
        TRACE_MARK(2002);
        goto skip_block;
    }
    TRACE_MARK(2003);
    r = r + 10;
skip_block:
    TRACE_MARK(2004);
    return r;
}
/* PROG-END id=20 */

/* PROG-BEGIN id=21 name=goto_backward_loop category=goto */
/* IN n 0 3 */
static int prog_21(int n) {
    int i = 0;
    int acc = 0;
    TRACE_MARK(2101);
again:
    TRACE_MARK(2102);
    if (i < n) {
        TRACE_MARK(2103);
        acc = acc + i;
        i = i + 1;
        goto again;
    }
    TRACE_MARK(2104);
    return acc;
}
/* PROG-END id=21 */

/* PROG-BEGIN id=22 name=goto_error_cleanup category=goto */
/* IN a 0 1 */
/* IN b 0 1 */
static int prog_22(int a, int b) {
    int rc = 0;
    TRACE_MARK(2201);
    if (a == 0) {
        TRACE_MARK(2202);
        rc = -1;
        goto cleanup;
    }
    TRACE_MARK(2203);
    if (b == 0) {
        TRACE_MARK(2204);
        rc = -2;
        goto cleanup;
    }
    TRACE_MARK(2205);
    rc = 1;
cleanup:
    TRACE_MARK(2206);
    return rc;
}
/* PROG-END id=22 */

/* PROG-BEGIN id=23 name=call_single_helper category=call */
/* IN x -1 1 */
static int prog_23(int x) {
    TRACE_MARK(2301);
    int r = h_branch_helper(x);
    TRACE_MARK(2302);
    return r;
}
/* PROG-END id=23 */

/* PROG-BEGIN id=24 name=call_chained_helpers category=call */
/* IN x 0 3 */
static int prog_24(int x) {
    TRACE_MARK(2401);
    int r = h_outer(x);
    TRACE_MARK(2402);
    return r;
}
/* PROG-END id=24 */

/* PROG-BEGIN id=25 name=call_in_branch category=call */
/* IN c 0 1 */
/* IN x 0 2 */
static int prog_25(int c, int x) {
    int r = 0;
    TRACE_MARK(2501);
    if (c != 0) {
        TRACE_MARK(2502);
        r = h_left_callee(x);
    } else {
        TRACE_MARK(2503);
        r = h_right_callee(x);
    }
    TRACE_MARK(2504);
    return r;
}
/* PROG-END id=25 */

/* PROG-BEGIN id=26 name=call_in_loop category=call */
/* IN n 0 3 */
static int prog_26(int n) {
    int acc = 0;
    TRACE_MARK(2601);
    for (int i = 0; i < n; i++) {
        TRACE_MARK(2602);
        acc = h_loop_step(acc, i);
    }
    TRACE_MARK(2603);
    return acc;
}
/* PROG-END id=26 */

/* PROG-BEGIN id=27 name=call_early_return category=call */
/* IN x -1 1 */
static int prog_27(int x) {
    TRACE_MARK(2701);
    int r = h_early_ret(x);
    TRACE_MARK(2702);
    return r;
}
/* PROG-END id=27 */

/* PROG-BEGIN id=28 name=fnptr_dispatch_two category=fnptr */
/* IN sel 0 1 */
/* IN x 1 2 */
static int prog_28(int sel, int x) {
    int (*fp)(int, int) = sel != 0 ? h_fp_add : h_fp_sub;
    TRACE_MARK(2801);
    int r = fp(x, 3);
    TRACE_MARK(2802);
    return r;
}
/* PROG-END id=28 */

/* PROG-BEGIN id=29 name=fnptr_dispatch_three category=fnptr */
/* IN sel 0 2 */
/* IN x 1 2 */
static int prog_29(int sel, int x) {
    int (*tbl[3])(int, int) = { h_fp_add, h_fp_sub, h_fp_mul };
    TRACE_MARK(2901);
    int r = tbl[sel](x, 2);
    TRACE_MARK(2902);
    return r;
}
/* PROG-END id=29 */

/* PROG-BEGIN id=30 name=fnptr_in_loop category=fnptr */
/* IN n 0 3 */
static int prog_30(int n) {
    int acc = 1;
    TRACE_MARK(3001);
    for (int i = 0; i < n; i++) {
        int (*fp)(int, int) = ((i & 1) == 0) ? h_fp_add : h_fp_sub;
        TRACE_MARK(3002);
        acc = fp(acc, i + 1);
    }
    TRACE_MARK(3003);
    return acc;
}
/* PROG-END id=30 */

/* PROG-BEGIN id=31 name=rec_countdown category=recursion */
/* IN n 0 3 */
static int prog_31(int n) {
    TRACE_MARK(3101);
    int r = h_rec_down(n);
    TRACE_MARK(3102);
    return r;
}
/* PROG-END id=31 */

/* PROG-BEGIN id=32 name=rec_branching category=recursion */
/* IN n 0 3 */
static int prog_32(int n) {
    TRACE_MARK(3201);
    int r = h_rec_branch(n);
    TRACE_MARK(3202);
    return r;
}
/* PROG-END id=32 */

/* PROG-BEGIN id=33 name=rec_mutual_even_odd category=recursion */
/* IN n 0 3 */
static int prog_33(int n) {
    TRACE_MARK(3301);
    int r = h_mut_a(n);
    TRACE_MARK(3302);
    return r;
}
/* PROG-END id=33 */

/* PROG-BEGIN id=34 name=memexec_pure_twice category=memexec */
/* IN x 0 3 */
static int prog_34(int x) {
    TRACE_MARK(3401);
    int a = h_pure_compute(x);
    TRACE_MARK(3402);
    int b = h_pure_compute(x);
    TRACE_MARK(3403);
    return a + b;
}
/* PROG-END id=34 */

/* PROG-BEGIN id=35 name=memexec_marked_twice category=memexec */
/* IN x -1 1 */
static int prog_35(int x) {
    TRACE_MARK(3501);
    int a = h_marked_cached(x);
    TRACE_MARK(3502);
    int b = h_marked_cached(x);
    TRACE_MARK(3503);
    return a + b;
}
/* PROG-END id=35 */

/* PROG-BEGIN id=36 name=memexec_after_branch category=memexec */
/* IN x 0 1 */
/* IN c 0 1 */
static int prog_36(int x, int c) {
    TRACE_MARK(3601);
    int a = h_marked_cached(x);
    if (c != 0) {
        TRACE_MARK(3602);
        a = a + 1;
    } else {
        TRACE_MARK(3603);
        a = a + 2;
    }
    int b = h_marked_cached(x);
    TRACE_MARK(3604);
    return a + b;
}
/* PROG-END id=36 */

/* PROG-BEGIN id=37 name=memexec_in_loop category=memexec */
/* IN x 0 2 */
static int prog_37(int x) {
    int sum = 0;
    TRACE_MARK(3701);
    for (int i = 0; i < 3; i++) {
        TRACE_MARK(3702);
        sum = sum + h_marked_cached(x);
    }
    TRACE_MARK(3703);
    return sum;
}
/* PROG-END id=37 */

/* PROG-BEGIN id=38 name=memexec_two_args category=memexec */
/* IN x 0 2 */
static int prog_38(int x) {
    TRACE_MARK(3801);
    int a = h_pair_cached(x, 1);
    TRACE_MARK(3802);
    int b = h_pair_cached(x, 2);
    TRACE_MARK(3803);
    int c = h_pair_cached(x, 1);
    TRACE_MARK(3804);
    return a + b + c;
}
/* PROG-END id=38 */

/* PROG-BEGIN id=39 name=combo_branch_loop_call category=combo */
/* IN c 0 1 */
/* IN n 0 3 */
static int prog_39(int c, int n) {
    int acc = 0;
    TRACE_MARK(3901);
    if (c == 0) {
        TRACE_MARK(3902);
        goto fast_exit;
    }
    for (int i = 0; i < n; i++) {
        TRACE_MARK(3903);
        acc = acc + h_branch_helper(i - 1);
        if (i == 2) {
            TRACE_MARK(3904);
            break;
        }
    }
fast_exit:
    TRACE_MARK(3905);
    return acc;
}
/* PROG-END id=39 */

/* PROG-BEGIN id=40 name=combo_fnptr_switch_memexec category=combo */
/* IN sel 0 2 */
/* IN x 0 1 */
static int prog_40(int sel, int x) {
    int (*fp)(int, int) = h_fp_add;
    TRACE_MARK(4001);
    switch (sel) {
    case 0:
        TRACE_MARK(4002);
        fp = h_fp_add;
        break;
    case 1:
        TRACE_MARK(4003);
        fp = h_fp_sub;
        break;
    default:
        TRACE_MARK(4004);
        fp = h_fp_mul;
        break;
    }
    int a = h_marked_cached(x);
    int b = fp(a, 2);
    int c = h_marked_cached(x);
    TRACE_MARK(4005);
    return b + c;
}
/* PROG-END id=40 */

/* Wrappers for table-driven concrete execution */
static int wrap_1(const int *a)  { return prog_1(a[0]); }
static int wrap_2(const int *a)  { return prog_2(a[0]); }
static int wrap_3(const int *a)  { return prog_3(a[0], a[1]); }
static int wrap_4(const int *a)  { return prog_4(a[0]); }
static int wrap_5(const int *a)  { return prog_5(a[0], a[1], a[2]); }
static int wrap_6(const int *a)  { return prog_6(a[0], a[1]); }
static int wrap_7(const int *a)  { return prog_7(a[0]); }
static int wrap_8(const int *a)  { return prog_8(a[0]); }
static int wrap_9(const int *a)  { return prog_9(a[0]); }
static int wrap_10(const int *a) { return prog_10(a[0]); }
static int wrap_11(const int *a) { return prog_11(a[0]); }
static int wrap_12(const int *a) { return prog_12(a[0], a[1]); }
static int wrap_13(const int *a) { return prog_13(a[0]); }
static int wrap_14(const int *a) { return prog_14(a[0]); }
static int wrap_15(const int *a) { return prog_15(a[0]); }
static int wrap_16(const int *a) { return prog_16(a[0]); }
static int wrap_17(const int *a) { return prog_17(a[0]); }
static int wrap_18(const int *a) { return prog_18(a[0]); }
static int wrap_19(const int *a) { return prog_19(a[0], a[1]); }
static int wrap_20(const int *a) { return prog_20(a[0]); }
static int wrap_21(const int *a) { return prog_21(a[0]); }
static int wrap_22(const int *a) { return prog_22(a[0], a[1]); }
static int wrap_23(const int *a) { return prog_23(a[0]); }
static int wrap_24(const int *a) { return prog_24(a[0]); }
static int wrap_25(const int *a) { return prog_25(a[0], a[1]); }
static int wrap_26(const int *a) { return prog_26(a[0]); }
static int wrap_27(const int *a) { return prog_27(a[0]); }
static int wrap_28(const int *a) { return prog_28(a[0], a[1]); }
static int wrap_29(const int *a) { return prog_29(a[0], a[1]); }
static int wrap_30(const int *a) { return prog_30(a[0]); }
static int wrap_31(const int *a) { return prog_31(a[0]); }
static int wrap_32(const int *a) { return prog_32(a[0]); }
static int wrap_33(const int *a) { return prog_33(a[0]); }
static int wrap_34(const int *a) { return prog_34(a[0]); }
static int wrap_35(const int *a) { return prog_35(a[0]); }
static int wrap_36(const int *a) { return prog_36(a[0], a[1]); }
static int wrap_37(const int *a) { return prog_37(a[0]); }
static int wrap_38(const int *a) { return prog_38(a[0]); }
static int wrap_39(const int *a) { return prog_39(a[0], a[1]); }
static int wrap_40(const int *a) { return prog_40(a[0], a[1]); }

static const prog_desc_t g_progs[40] = {
    { 1,  "if_else_basic",             "branch",    wrap_1,  1, { {"x", -1, 1} } },
    { 2,  "if_one_sided",              "branch",    wrap_2,  1, { {"x", -1, 1} } },
    { 3,  "if_nested_2x2",             "branch",    wrap_3,  2, { {"x", 0, 1}, {"y", 0, 1} } },
    { 4,  "if_else_chain",             "branch",    wrap_4,  1, { {"x", 0, 3} } },
    { 5,  "if_sequential_diamonds",    "branch",    wrap_5,  3, { {"a", 0, 1}, {"b", 0, 1}, {"c", 0, 1} } },
    { 6,  "short_circuit_and_or",      "branch",    wrap_6,  2, { {"a", 0, 1}, {"b", 0, 1} } },
    { 7,  "switch_basic",              "switch",    wrap_7,  1, { {"x", 0, 4} } },
    { 8,  "switch_fallthrough",        "switch",    wrap_8,  1, { {"x", 0, 3} } },
    { 9,  "switch_in_loop",            "switch",    wrap_9,  1, { {"n", 0, 3} } },
    { 10, "for_zero_to_three",         "loop",      wrap_10, 1, { {"n", 0, 3} } },
    { 11, "for_fixed_five",            "loop",      wrap_11, 1, { {"x", 0, 2} } },
    { 12, "for_nested_rect",           "loop",      wrap_12, 2, { {"n", 0, 2}, {"m", 0, 2} } },
    { 13, "for_nested_tri",            "loop",      wrap_13, 1, { {"n", 0, 3} } },
    { 14, "while_basic",               "loop",      wrap_14, 1, { {"n", 0, 4} } },
    { 15, "do_while_basic",            "loop",      wrap_15, 1, { {"n", 0, 3} } },
    { 16, "loop_break_early",          "loop",      wrap_16, 1, { {"stop", 0, 4} } },
    { 17, "loop_continue_skip",        "loop",      wrap_17, 1, { {"n", 0, 4} } },
    { 18, "loop_break_and_continue",   "loop",      wrap_18, 1, { {"lim", 0, 5} } },
    { 19, "loop_nested_break",         "loop",      wrap_19, 2, { {"n", 0, 2}, {"stop", 0, 2} } },
    { 20, "goto_forward_skip",         "goto",      wrap_20, 1, { {"flag", 0, 1} } },
    { 21, "goto_backward_loop",        "goto",      wrap_21, 1, { {"n", 0, 3} } },
    { 22, "goto_error_cleanup",        "goto",      wrap_22, 2, { {"a", 0, 1}, {"b", 0, 1} } },
    { 23, "call_single_helper",        "call",      wrap_23, 1, { {"x", -1, 1} } },
    { 24, "call_chained_helpers",      "call",      wrap_24, 1, { {"x", 0, 3} } },
    { 25, "call_in_branch",            "call",      wrap_25, 2, { {"c", 0, 1}, {"x", 0, 2} } },
    { 26, "call_in_loop",              "call",      wrap_26, 1, { {"n", 0, 3} } },
    { 27, "call_early_return",         "call",      wrap_27, 1, { {"x", -1, 1} } },
    { 28, "fnptr_dispatch_two",        "fnptr",     wrap_28, 2, { {"sel", 0, 1}, {"x", 1, 2} } },
    { 29, "fnptr_dispatch_three",      "fnptr",     wrap_29, 2, { {"sel", 0, 2}, {"x", 1, 2} } },
    { 30, "fnptr_in_loop",             "fnptr",     wrap_30, 1, { {"n", 0, 3} } },
    { 31, "rec_countdown",             "recursion", wrap_31, 1, { {"n", 0, 3} } },
    { 32, "rec_branching",             "recursion", wrap_32, 1, { {"n", 0, 3} } },
    { 33, "rec_mutual_even_odd",       "recursion", wrap_33, 1, { {"n", 0, 3} } },
    { 34, "memexec_pure_twice",        "memexec",   wrap_34, 1, { {"x", 0, 3} } },
    { 35, "memexec_marked_twice",      "memexec",   wrap_35, 1, { {"x", -1, 1} } },
    { 36, "memexec_after_branch",      "memexec",   wrap_36, 2, { {"x", 0, 1}, {"c", 0, 1} } },
    { 37, "memexec_in_loop",           "memexec",   wrap_37, 1, { {"x", 0, 2} } },
    { 38, "memexec_two_args",          "memexec",   wrap_38, 1, { {"x", 0, 2} } },
    { 39, "combo_branch_loop_call",    "combo",     wrap_39, 2, { {"c", 0, 1}, {"n", 0, 3} } },
    { 40, "combo_fnptr_switch_memexec","combo",     wrap_40, 2, { {"sel", 0, 2}, {"x", 0, 1} } }
};

static int g_total_records = 0;

static void emit_trace_line(const prog_desc_t *p, const int *args, int ret) {
    printf("T %d ", p->id);
    for (int i = 0; i < p->nparams; i++) {
        if (i > 0) {
            putchar(',');
        }
        printf("%d", args[i]);
    }
    printf(" | %d | ", ret);
    for (int i = 0; i < g_trace_len; i++) {
        if (i > 0) {
            putchar(',');
        }
        printf("%d", g_trace_buf[i]);
    }
    putchar('\n');
    g_total_records = g_total_records + 1;
}

static void run_prog_rec(const prog_desc_t *p, int idx, int *args) {
    if (idx == p->nparams) {
        g_trace_len = 0;
        g_trace_overflow = 0;
        int ret = p->call(args);
        if (g_trace_overflow != 0) {
            fprintf(stderr, "TRACE_OVERFLOW prog=%d\n", p->id);
        }
        emit_trace_line(p, args, ret);
        return;
    }
    for (int v = p->params[idx].lo; v <= p->params[idx].hi; v++) {
        args[idx] = v;
        run_prog_rec(p, idx + 1, args);
    }
}

int main(void) {
    int args[MAXP];
    for (int i = 0; i < 40; i++) {
        run_prog_rec(&g_progs[i], 0, args);
    }
    printf("TOTAL %d\n", g_total_records);
    return g_tr_mark == -999999 ? 1 : 0;
}
