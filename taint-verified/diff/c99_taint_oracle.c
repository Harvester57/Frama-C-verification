/* Real C99 paired-input non-interference oracle for Taint_core verification.

   Purpose
   -------
   This file holds 60 strictly UB-free C99 programs exercising the "taint"
   abstract domain of Frama-C Eva (-eva-domains taint): direct data flow,
   control-flow (indirect) taint across branches/switches/goto/early-return/
   loops/short-circuit operators, array/pointer indirect addressing and weak
   writes, structs/unions/bitfields/partial byte writes, interprocedural
   calls/recursion/memexec reuse, and sanitization/precision edge cases.

   Paired-input non-interference check:
   For every program and every public input tuple (PUB), the driver runs the
   program on multiple tainted input tuples (TAINT) differing ONLY in tainted
   sources. Whenever an observed variable takes two different concrete values
   across a pair (sec_a, sec_b) with identical public inputs, that variable
   exhibits a concrete non-interference dependence and MUST be reported
   tainted (Direct or Indirect) by any sound taint analysis.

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
     / * PROG-BEGIN id=<n> name=<ident> * /
     / * IN <param> <lo> <hi> <PUB|TAINT> * /
     / * OBS <name> <kind> * /
     static void prog_<n>(...) { ... SNAP(pt, var); ... / * EPILOGUE * / OBSERVE(slot, var); ... }
     / * PROG-END id=<n> * /

   Output format
   -------------
     S <id> <point> <in_hex...> | <var>=<hex>
     R <id> <in_hex...> | <var0>=<hex0> ...
     P <id> <point> <var> <differs_0_or_1>   (point=0 is epilogue, >0 is SNAP)
     TOTAL <records>                         (count of S + R + P lines)
*/

#include <stdint.h>

#define MAXP 4
#define MAXO 6
#define SNAP_CAP 256
#define MAX_SNAP_KEYS 16

static unsigned long long g_obs_val[MAXO];
static int g_obs_tag[MAXO];

static int g_snap_point[SNAP_CAP];
static const char *g_snap_name[SNAP_CAP];
static unsigned long long g_snap_val[SNAP_CAP];
static int g_snap_n = 0;
static int g_snap_overflow = 0;

#define OBSERVE(slot, value)                                 \
    do {                                                     \
        g_obs_val[(slot)] = (unsigned long long)(value);     \
        g_obs_tag[(slot)] = g_obs_tag[(slot)] + 1;           \
    } while (0)

#define SNAP(point, name)                                        \
    do {                                                         \
        if (g_snap_n < SNAP_CAP) {                               \
            g_snap_point[g_snap_n] = (point);                    \
            g_snap_name[g_snap_n] = #name;                       \
            g_snap_val[g_snap_n] = (unsigned long long)(name);   \
            g_snap_n = g_snap_n + 1;                             \
        } else {                                                 \
            g_snap_overflow = 1;                                 \
        }                                                        \
    } while (0)

typedef struct {
    long long i;
} arg_t;

enum { P_PUB = 0, P_TAINT = 1 };

typedef struct {
    const char *name;
    int tainted;
    long long lo;
    long long hi;
    long long step;
} param_desc_t;

typedef struct {
    const char *name;
} obs_desc_t;

typedef struct {
    int id;
    const char *name;
    void (*call)(const arg_t *);
    int nparams;
    param_desc_t params[MAXP];
    int nobs;
    obs_desc_t obs[MAXO];
} prog_desc_t;

/* HELPERS-BEGIN */
static int g_shared_taint = 0;
static int g_shared_clean = 0;

struct pair_s {
    int a;
    int b;
};

union u32_bytes {
    uint32_t u32;
    uint8_t b[4];
};

struct bf_s {
    unsigned int lo : 4;
    unsigned int hi : 4;
};

static int h_add(int x, int y) {
    return x + y;
}

static void h_set_ptr(int *p, int v) {
    *p = v;
}

static void h_inc_ptr(int *p) {
    *p = *p + 1;
}

static int h_early_ret(int c, int p) {
    if (c > 0) {
        return 10 + p;
    }
    return 20 + p;
}

static int h_id_cache(int x) {
    return x * 2 + 1;
}

static void h_touch_global(int x) {
    g_shared_taint = x + 3;
}

static int h_rec_sum(int n, int v) {
    if (n <= 0) {
        return v;
    }
    return h_rec_sum(n - 1, v + 1);
}

static void h_rec_mutate(int depth, int *target, int val) {
    int local = depth;
    if (depth <= 0) {
        *target = val + local;
        return;
    }
    h_rec_mutate(depth - 1, target, val);
}

static int h_mut_b(int n, int v);

static int h_mut_a(int n, int v) {
    if (n <= 0) {
        return v;
    }
    return h_mut_b(n - 1, v + 2);
}

static int h_mut_b(int n, int v) {
    if (n <= 0) {
        return v;
    }
    return h_mut_a(n - 1, v + 1);
}

static int h_leaf(int x) {
    return x + 5;
}

static int h_mid(int x) {
    return h_leaf(x) * 2;
}

static int h_top(int x) {
    return h_mid(x) - 1;
}

static int h_static_accum(int reset, int x) {
    static int acc = 0;
    if (reset) {
        acc = 0;
    }
    acc = acc + x;
    return acc;
}
/* HELPERS-END */

/* ========================================================================
   Category 1: Direct data flow (1..10)
   ======================================================================== */

/* PROG-BEGIN id=1 name=direct_copy */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_1(int pub, int sec) {
    int y = sec;
    int z = pub;
    SNAP(1, y);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=1 */

/* PROG-BEGIN id=2 name=direct_arith */
/* IN pub 1 3 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_2(int pub, int sec) {
    int y = sec * 3 + pub;
    int z = pub * 2 + 1;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=2 */

/* PROG-BEGIN id=3 name=direct_bitwise */
/* IN pub 1 3 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_3(int pub, int sec) {
    int y = (sec ^ pub) | 4;
    int z = (pub & 3) + 1;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=3 */

/* PROG-BEGIN id=4 name=direct_strong_overwrite */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS w int */
static void prog_4(int pub, int sec) {
    int y = sec + 1;
    int w = y;
    SNAP(1, y);
    y = pub + 42;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, w);
}
/* PROG-END id=4 */

/* PROG-BEGIN id=5 name=direct_self_cancel */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_5(int pub, int sec) {
    int y = (sec - sec) + pub;
    int z = (sec & 0) + pub;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=5 */

/* PROG-BEGIN id=6 name=direct_casts_shifts */
/* IN pub 0 2 PUB */
/* IN sec 0 15 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_6(int pub, int sec) {
    uint8_t b = (uint8_t)(sec & 0xFF);
    int y = (int)(b >> 1) + pub;
    int z = (int)((uint8_t)(pub & 0xFF));
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=6 */

/* PROG-BEGIN id=7 name=direct_two_secrets */
/* IN pub 0 1 PUB */
/* IN sec0 0 2 TAINT */
/* IN sec1 0 2 TAINT */
/* OBS a int */
/* OBS b int */
/* OBS c int */
static void prog_7(int pub, int sec0, int sec1) {
    int a = sec0 + pub;
    int b = sec1 + pub;
    int c = a + b;
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
    OBSERVE(2, c);
}
/* PROG-END id=7 */

/* PROG-BEGIN id=8 name=direct_global_prop */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_8(int pub, int sec) {
    g_shared_taint = sec + 5;
    g_shared_clean = pub + 5;
    int y = g_shared_taint;
    int z = g_shared_clean;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=8 */

/* PROG-BEGIN id=9 name=direct_ternary_cond */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_9(int pub, int sec) {
    int y = (sec > 1) ? 10 : 20;
    int z = (pub > 0) ? 1 : 2;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=9 */

/* PROG-BEGIN id=10 name=direct_ternary_val */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_10(int pub, int sec) {
    int y = (pub > 0) ? sec : 0;
    int z = (pub > 0) ? 7 : 3;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=10 */

/* ========================================================================
   Category 2: Control-flow (indirect) taint (11..22)
   ======================================================================== */

/* PROG-BEGIN id=11 name=ctrl_if_else */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_11(int pub, int sec) {
    int y = 0;
    int z = pub + 1;
    if (sec > 1) {
        y = 10;
    } else {
        y = 20;
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=11 */

/* PROG-BEGIN id=12 name=ctrl_if_one_sided */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_12(int pub, int sec) {
    int y = 5;
    int z = pub + 2;
    if (sec > 1) {
        y = 99;
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=12 */

/* PROG-BEGIN id=13 name=ctrl_nested_if */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_13(int pub, int sec) {
    int y = 0;
    int z = 0;
    if (sec > 0) {
        if (pub > 0) {
            y = 7;
        }
    }
    if (pub > 0) {
        z = 3;
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=13 */

/* PROG-BEGIN id=14 name=ctrl_nested_pub_then_sec */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_14(int pub, int sec) {
    int y = 0;
    int z = 1;
    if (pub > 0) {
        z = 2;
        if (sec > 1) {
            y = 11;
        }
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=14 */

/* PROG-BEGIN id=15 name=ctrl_switch */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_15(int pub, int sec) {
    int y = 0;
    int z = pub + 4;
    switch (sec) {
    case 0:
        y = 10;
        break;
    case 1:
        y = 20;
        break;
    case 2:
        y = 30;
        break;
    default:
        y = 40;
        break;
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=15 */

/* PROG-BEGIN id=16 name=ctrl_switch_fallthrough */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_16(int pub, int sec) {
    int y = 0;
    int z = pub;
    switch (sec) {
    case 0:
        y += 1;
        /* fallthrough */
    case 1:
        y += 2;
        break;
    default:
        y = 9;
        break;
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=16 */

/* PROG-BEGIN id=17 name=ctrl_goto */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_17(int pub, int sec) {
    int y = 0;
    int z = pub + 1;
    if (sec > 1) {
        goto skip;
    }
    y = 15;
skip:
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=17 */

/* PROG-BEGIN id=18 name=ctrl_early_return_helper */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_18(int pub, int sec) {
    int y = h_early_ret(sec, pub);
    int z = pub + 3;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=18 */

/* PROG-BEGIN id=19 name=ctrl_while_tainted_bound */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_19(int pub, int sec) {
    int y = 0;
    int i = 0;
    int z = pub + 10;
    while (i < sec) {
        y = y + 2;
        i = i + 1;
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=19 */

/* PROG-BEGIN id=20 name=ctrl_for_break */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_20(int pub, int sec) {
    int y = 0;
    int z = pub + 5;
    int i;
    for (i = 0; i < 4; i++) {
        if (i == sec) {
            break;
        }
        y = y + 1;
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=20 */

/* PROG-BEGIN id=21 name=ctrl_for_continue */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_21(int pub, int sec) {
    int y = 0;
    int z = pub + 1;
    int i;
    for (i = 0; i < 4; i++) {
        if (i == sec) {
            continue;
        }
        y = y + (i + 1);
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=21 */

/* PROG-BEGIN id=22 name=ctrl_short_circuit */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS w int */
/* OBS z int */
static void prog_22(int pub, int sec) {
    int y = 0;
    int w = 0;
    int z = pub + 7;
    if (pub > 0 && sec > 1) {
        y = 1;
    }
    if (pub == 0 || sec > 2) {
        w = 1;
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, w);
    OBSERVE(2, z);
}
/* PROG-END id=22 */

/* ========================================================================
   Category 3: Arrays, pointers, and indirect addressing (23..34)
   ======================================================================== */

/* PROG-BEGIN id=23 name=arr_read_tainted_idx */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_23(int pub, int sec) {
    int a[4] = {10, 20, 30, 40};
    int y = a[sec];
    int z = a[pub];
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=23 */

/* PROG-BEGIN id=24 name=arr_write_tainted_idx */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS a0 int */
/* OBS a1 int */
/* OBS a2 int */
/* OBS a3 int */
static void prog_24(int pub, int sec) {
    int a[4] = {1, 2, 3, 4};
    a[sec] = 99 + pub;
    /* EPILOGUE */
    OBSERVE(0, a[0]);
    OBSERVE(1, a[1]);
    OBSERVE(2, a[2]);
    OBSERVE(3, a[3]);
}
/* PROG-END id=24 */

/* PROG-BEGIN id=25 name=arr_weak_write_no_untaint */
/* IN pub 0 1 PUB */
/* IN sec0 0 2 TAINT */
/* IN sec1 0 3 TAINT */
/* OBS a0 int */
/* OBS a1 int */
static void prog_25(int pub, int sec0, int sec1) {
    int a[4] = {0, 0, 0, 0};
    a[0] = sec0 + pub;
    a[sec1] = 0;
    /* EPILOGUE */
    OBSERVE(0, a[0]);
    OBSERVE(1, a[1]);
}
/* PROG-END id=25 */

/* PROG-BEGIN id=26 name=arr_write_pub_idx */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS a0 int */
/* OBS a2 int */
static void prog_26(int pub, int sec) {
    int a[4] = {10, 20, 30, 40};
    a[pub] = sec;
    /* EPILOGUE */
    OBSERVE(0, a[0]);
    OBSERVE(1, a[2]);
}
/* PROG-END id=26 */

/* PROG-BEGIN id=27 name=ptr_select_tainted_cond */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_27(int pub, int sec) {
    int x = 1;
    int y = 2;
    int z = pub + 3;
    int *p = (sec > 1) ? &x : &y;
    *p = 7;
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, y);
    OBSERVE(2, z);
}
/* PROG-END id=27 */

/* PROG-BEGIN id=28 name=ptr_arith_tainted_read */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_28(int pub, int sec) {
    int a[4] = {5, 15, 25, 35};
    int *p = a + sec;
    int y = *p;
    int z = *(a + pub);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=28 */

/* PROG-BEGIN id=29 name=ptr_arith_tainted_write */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS a0 int */
/* OBS a3 int */
static void prog_29(int pub, int sec) {
    int a[4] = {1, 2, 3, 4};
    int *p = a + sec;
    *p = 50 + pub;
    /* EPILOGUE */
    OBSERVE(0, a[0]);
    OBSERVE(1, a[3]);
}
/* PROG-END id=29 */

/* PROG-BEGIN id=30 name=ptr_alias_direct */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_30(int pub, int sec) {
    int x = 0;
    int z = pub;
    int *p = &x;
    int *q = p;
    *p = sec + 1;
    int y = *q;
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, y);
    OBSERVE(2, z);
}
/* PROG-END id=30 */

/* PROG-BEGIN id=31 name=ptr_double_indirect */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS x int */
/* OBS y int */
static void prog_31(int pub, int sec) {
    int x = pub;
    int y = 0;
    int *p = &x;
    int **pp = &p;
    if (sec > 1) {
        p = &y;
    }
    **pp = 42;
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, y);
}
/* PROG-END id=31 */

/* PROG-BEGIN id=32 name=arr_2d_tainted_row */
/* IN pub 0 1 PUB */
/* IN sec 0 1 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_32(int pub, int sec) {
    int m[2][2] = {{1, 2}, {3, 4}};
    int y = m[sec][pub];
    int z = m[0][pub];
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=32 */

/* PROG-BEGIN id=33 name=ptr_cond_read */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_33(int pub, int sec) {
    int a = 10 + pub;
    int b = 20 + pub;
    int *p = (sec > 1) ? &a : &b;
    int y = *p;
    int z = a;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=33 */

/* PROG-BEGIN id=34 name=arr_indirect_chain */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_34(int pub, int sec) {
    int idx[4] = {3, 2, 1, 0};
    int val[4] = {11, 22, 33, 44};
    int k = idx[sec];
    int y = val[k];
    int z = val[pub];
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=34 */

/* ========================================================================
   Category 4: Structs, unions, bitfields, partial writes (35..44)
   ======================================================================== */

/* PROG-BEGIN id=35 name=struct_field_isolation */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS sa int */
/* OBS sb int */
static void prog_35(int pub, int sec) {
    struct pair_s s;
    s.a = sec;
    s.b = pub + 1;
    int sa = s.a;
    int sb = s.b;
    /* EPILOGUE */
    OBSERVE(0, sa);
    OBSERVE(1, sb);
}
/* PROG-END id=35 */

/* PROG-BEGIN id=36 name=struct_copy */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS s2a int */
/* OBS s2b int */
static void prog_36(int pub, int sec) {
    struct pair_s s1;
    struct pair_s s2;
    s1.a = sec + 2;
    s1.b = pub + 3;
    s2 = s1;
    int s2a = s2.a;
    int s2b = s2.b;
    /* EPILOGUE */
    OBSERVE(0, s2a);
    OBSERVE(1, s2b);
}
/* PROG-END id=36 */

/* PROG-BEGIN id=37 name=struct_partial_overwrite */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS sa int */
/* OBS sb int */
static void prog_37(int pub, int sec) {
    struct pair_s s;
    s.a = sec;
    s.b = sec + 1;
    s.a = pub;
    int sa = s.a;
    int sb = s.b;
    /* EPILOGUE */
    OBSERVE(0, sa);
    OBSERVE(1, sb);
}
/* PROG-END id=37 */

/* PROG-BEGIN id=38 name=union_aliasing */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS b0 int */
/* OBS z int */
static void prog_38(int pub, int sec) {
    union u32_bytes u;
    u.u32 = (uint32_t)(sec + 0x100u);
    int b0 = (int)u.b[0];
    int z = pub + 1;
    /* EPILOGUE */
    OBSERVE(0, b0);
    OBSERVE(1, z);
}
/* PROG-END id=38 */

/* PROG-BEGIN id=39 name=union_partial_byte_overwrite */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS b0 int */
/* OBS b1 int */
static void prog_39(int pub, int sec) {
    union u32_bytes u;
    u.u32 = ((uint32_t)sec << 8) | (uint32_t)(sec & 0xFF);
    u.b[0] = (uint8_t)pub;
    int b0 = (int)u.b[0];
    int b1 = (int)u.b[1];
    /* EPILOGUE */
    OBSERVE(0, b0);
    OBSERVE(1, b1);
}
/* PROG-END id=39 */

/* PROG-BEGIN id=40 name=bitfield_isolation */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS lo int */
/* OBS hi int */
static void prog_40(int pub, int sec) {
    struct bf_s bf;
    bf.lo = (unsigned int)(sec & 7);
    bf.hi = (unsigned int)(pub & 7);
    int lo = (int)bf.lo;
    int hi = (int)bf.hi;
    /* EPILOGUE */
    OBSERVE(0, lo);
    OBSERVE(1, hi);
}
/* PROG-END id=40 */

/* PROG-BEGIN id=41 name=bitfield_overwrite */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS lo int */
/* OBS hi int */
static void prog_41(int pub, int sec) {
    struct bf_s bf;
    bf.lo = (unsigned int)(sec & 7);
    bf.hi = (unsigned int)(sec & 7);
    bf.lo = (unsigned int)(pub & 7);
    int lo = (int)bf.lo;
    int hi = (int)bf.hi;
    /* EPILOGUE */
    OBSERVE(0, lo);
    OBSERVE(1, hi);
}
/* PROG-END id=41 */

/* PROG-BEGIN id=42 name=byte_copy_loop */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS d0 int */
/* OBS d1 int */
static void prog_42(int pub, int sec) {
    uint8_t src[4];
    uint8_t dst[4];
    int i;
    src[0] = (uint8_t)sec;
    src[1] = (uint8_t)pub;
    src[2] = 0;
    src[3] = 0;
    for (i = 0; i < 4; i++) {
        dst[i] = src[i];
    }
    int d0 = (int)dst[0];
    int d1 = (int)dst[1];
    /* EPILOGUE */
    OBSERVE(0, d0);
    OBSERVE(1, d1);
}
/* PROG-END id=42 */

/* PROG-BEGIN id=43 name=overlap_shift_array */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS a0 int */
/* OBS a1 int */
/* OBS a2 int */
static void prog_43(int pub, int sec) {
    int a[4] = {pub, sec, 5, 6};
    a[2] = a[1];
    a[1] = a[0];
    /* EPILOGUE */
    OBSERVE(0, a[0]);
    OBSERVE(1, a[1]);
    OBSERVE(2, a[2]);
}
/* PROG-END id=43 */

/* PROG-BEGIN id=44 name=array_of_structs_tainted_idx */
/* IN pub 0 1 PUB */
/* IN sec 0 1 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_44(int pub, int sec) {
    struct pair_s arr[2];
    arr[0].a = 10;
    arr[0].b = 20;
    arr[1].a = 30;
    arr[1].b = 40;
    int y = arr[sec].a;
    int z = arr[pub].b;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=44 */

/* ========================================================================
   Category 5: Interprocedural calls, recursion, memexec (45..52)
   ======================================================================== */

/* PROG-BEGIN id=45 name=call_direct_prop */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_45(int pub, int sec) {
    int y = h_add(sec, pub);
    int z = h_add(pub, 1);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=45 */

/* PROG-BEGIN id=46 name=call_ptr_mutate */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS x int */
/* OBS z int */
static void prog_46(int pub, int sec) {
    int x = 0;
    int z = 0;
    h_set_ptr(&x, sec + 1);
    h_set_ptr(&z, pub + 1);
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, z);
}
/* PROG-END id=46 */

/* PROG-BEGIN id=47 name=call_under_tainted_branch */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_47(int pub, int sec) {
    int y = 0;
    int z = pub;
    if (sec > 1) {
        h_inc_ptr(&y);
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=47 */

/* PROG-BEGIN id=48 name=call_memexec_two_calls */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS r1 int */
/* OBS r2 int */
static void prog_48(int pub, int sec) {
    int r1 = h_id_cache(pub);
    int r2 = h_id_cache(sec);
    /* EPILOGUE */
    OBSERVE(0, r1);
    OBSERVE(1, r2);
}
/* PROG-END id=48 */

/* PROG-BEGIN id=49 name=call_memexec_global */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS r1 int */
/* OBS r2 int */
static void prog_49(int pub, int sec) {
    h_touch_global(pub);
    int r1 = g_shared_taint;
    h_touch_global(sec);
    int r2 = g_shared_taint;
    /* EPILOGUE */
    OBSERVE(0, r1);
    OBSERVE(1, r2);
}
/* PROG-END id=49 */

/* PROG-BEGIN id=50 name=call_direct_recursion */
/* IN pub 1 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_50(int pub, int sec) {
    int y = h_rec_sum(pub, sec);
    int z = h_rec_sum(pub, 0);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=50 */

/* PROG-BEGIN id=51 name=call_recursion_ptr_mutate */
/* IN pub 1 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS x int */
/* OBS z int */
static void prog_51(int pub, int sec) {
    int x = 0;
    int z = pub + 1;
    h_rec_mutate(pub, &x, sec);
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, z);
}
/* PROG-END id=51 */

/* PROG-BEGIN id=52 name=call_mutual_rec_and_chain */
/* IN pub 1 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS w int */
/* OBS z int */
static void prog_52(int pub, int sec) {
    int y = h_mut_a(pub, sec);
    int w = h_top(sec);
    int z = h_top(pub);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, w);
    OBSERVE(2, z);
}
/* PROG-END id=52 */

/* ========================================================================
   Category 6: Precision, sanitization, and edge cases (53..60)
   ======================================================================== */

/* PROG-BEGIN id=53 name=edge_same_const_both_branches */
/* IN pub 0 1 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS z int */
static void prog_53(int pub, int sec) {
    int y = 0;
    int z = pub;
    if (sec > 1) {
        y = 5;
    } else {
        y = 5;
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
}
/* PROG-END id=53 */

/* PROG-BEGIN id=54 name=edge_overwrite_after_join */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS y int */
/* OBS w int */
static void prog_54(int pub, int sec) {
    int y = 0;
    if (sec > 1) {
        y = 1;
    } else {
        y = 2;
    }
    int w = y;
    SNAP(1, y);
    y = pub + 9;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, w);
}
/* PROG-END id=54 */

/* PROG-BEGIN id=55 name=edge_ctrl_scope_exit */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS x int */
/* OBS z int */
static void prog_55(int pub, int sec) {
    int x = 0;
    if (sec > 1) {
        x = 1;
    }
    int z = pub + 1;
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, z);
}
/* PROG-END id=55 */

/* PROG-BEGIN id=56 name=edge_seq_independent_ifs */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS a int */
/* OBS b int */
static void prog_56(int pub, int sec) {
    int a = 0;
    int b = 0;
    if (sec > 1) {
        a = 1;
    }
    if (pub > 0) {
        b = 1;
    }
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=56 */

/* PROG-BEGIN id=57 name=edge_static_local_retain */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS r1 int */
/* OBS r2 int */
static void prog_57(int pub, int sec) {
    int r1 = h_static_accum(1, sec);
    int r2 = h_static_accum(0, pub);
    /* EPILOGUE */
    OBSERVE(0, r1);
    OBSERVE(1, r2);
}
/* PROG-END id=57 */

/* PROG-BEGIN id=58 name=edge_loop_accum_vs_counter */
/* IN pub 1 3 PUB */
/* IN sec 0 3 TAINT */
/* OBS acc int */
/* OBS cnt int */
static void prog_58(int pub, int sec) {
    int acc = 0;
    int cnt = 0;
    int i;
    for (i = 0; i < pub; i++) {
        acc = acc + sec;
        cnt = cnt + 1;
    }
    /* EPILOGUE */
    OBSERVE(0, acc);
    OBSERVE(1, cnt);
}
/* PROG-END id=58 */

/* PROG-BEGIN id=59 name=edge_conditional_swap */
/* IN pub 0 2 PUB */
/* IN sec 0 3 TAINT */
/* OBS a int */
/* OBS b int */
static void prog_59(int pub, int sec) {
    int a = 10 + pub;
    int b = 20 + pub;
    if ((sec & 1) != 0) {
        int t = a;
        a = b;
        b = t;
    }
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=59 */

/* PROG-BEGIN id=60 name=edge_bitpack_high_low */
/* IN pub 0 3 PUB */
/* IN sec 0 3 TAINT */
/* OBS packed int */
/* OBS lo int */
/* OBS hi int */
static void prog_60(int pub, int sec) {
    unsigned int packed = (((unsigned int)sec & 15u) << 4) | ((unsigned int)pub & 15u);
    int lo = (int)(packed & 15u);
    int hi = (int)((packed >> 4) & 15u);
    /* EPILOGUE */
    OBSERVE(0, packed);
    OBSERVE(1, lo);
    OBSERVE(2, hi);
}
/* PROG-END id=60 */

/* ========================================================================
   Driver wrappers and table
   ======================================================================== */

#define WRAP2(n) static void call_##n(const arg_t *a) { prog_##n((int)a[0].i, (int)a[1].i); }
#define WRAP3(n) static void call_##n(const arg_t *a) { prog_##n((int)a[0].i, (int)a[1].i, (int)a[2].i); }

WRAP2(1)  WRAP2(2)  WRAP2(3)  WRAP2(4)  WRAP2(5)  WRAP2(6)  WRAP3(7)  WRAP2(8)  WRAP2(9)  WRAP2(10)
WRAP2(11) WRAP2(12) WRAP2(13) WRAP2(14) WRAP2(15) WRAP2(16) WRAP2(17) WRAP2(18) WRAP2(19) WRAP2(20)
WRAP2(21) WRAP2(22) WRAP2(23) WRAP2(24) WRAP3(25) WRAP2(26) WRAP2(27) WRAP2(28) WRAP2(29) WRAP2(30)
WRAP2(31) WRAP2(32) WRAP2(33) WRAP2(34) WRAP2(35) WRAP2(36) WRAP2(37) WRAP2(38) WRAP2(39) WRAP2(40)
WRAP2(41) WRAP2(42) WRAP2(43) WRAP2(44) WRAP2(45) WRAP2(46) WRAP2(47) WRAP2(48) WRAP2(49) WRAP2(50)
WRAP2(51) WRAP2(52) WRAP2(53) WRAP2(54) WRAP2(55) WRAP2(56) WRAP2(57) WRAP2(58) WRAP2(59) WRAP2(60)

#include <stdio.h>
#include <string.h>

static const prog_desc_t PROGS[] = {
    { 1, "direct_copy", call_1, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 2, "direct_arith", call_2, 2, {{"pub", P_PUB, 1, 3, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 3, "direct_bitwise", call_3, 2, {{"pub", P_PUB, 1, 3, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 4, "direct_strong_overwrite", call_4, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"w"}} },
    { 5, "direct_self_cancel", call_5, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 6, "direct_casts_shifts", call_6, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 15, 5}}, 2, {{"y"}, {"z"}} },
    { 7, "direct_two_secrets", call_7, 3, {{"pub", P_PUB, 0, 1, 1}, {"sec0", P_TAINT, 0, 2, 1}, {"sec1", P_TAINT, 0, 2, 1}}, 3, {{"a"}, {"b"}, {"c"}} },
    { 8, "direct_global_prop", call_8, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 9, "direct_ternary_cond", call_9, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 10, "direct_ternary_val", call_10, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 11, "ctrl_if_else", call_11, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 12, "ctrl_if_one_sided", call_12, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 13, "ctrl_nested_if", call_13, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 14, "ctrl_nested_pub_then_sec", call_14, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 15, "ctrl_switch", call_15, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 16, "ctrl_switch_fallthrough", call_16, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 17, "ctrl_goto", call_17, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 18, "ctrl_early_return_helper", call_18, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 19, "ctrl_while_tainted_bound", call_19, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 20, "ctrl_for_break", call_20, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 21, "ctrl_for_continue", call_21, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 22, "ctrl_short_circuit", call_22, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 3, {{"y"}, {"w"}, {"z"}} },
    { 23, "arr_read_tainted_idx", call_23, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 24, "arr_write_tainted_idx", call_24, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 4, {{"a0"}, {"a1"}, {"a2"}, {"a3"}} },
    { 25, "arr_weak_write_no_untaint", call_25, 3, {{"pub", P_PUB, 0, 1, 1}, {"sec0", P_TAINT, 0, 2, 1}, {"sec1", P_TAINT, 0, 3, 1}}, 2, {{"a0"}, {"a1"}} },
    { 26, "arr_write_pub_idx", call_26, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"a0"}, {"a2"}} },
    { 27, "ptr_select_tainted_cond", call_27, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 3, {{"x"}, {"y"}, {"z"}} },
    { 28, "ptr_arith_tainted_read", call_28, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 29, "ptr_arith_tainted_write", call_29, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"a0"}, {"a3"}} },
    { 30, "ptr_alias_direct", call_30, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 3, {{"x"}, {"y"}, {"z"}} },
    { 31, "ptr_double_indirect", call_31, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"x"}, {"y"}} },
    { 32, "arr_2d_tainted_row", call_32, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 1, 1}}, 2, {{"y"}, {"z"}} },
    { 33, "ptr_cond_read", call_33, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 34, "arr_indirect_chain", call_34, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 35, "struct_field_isolation", call_35, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"sa"}, {"sb"}} },
    { 36, "struct_copy", call_36, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"s2a"}, {"s2b"}} },
    { 37, "struct_partial_overwrite", call_37, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"sa"}, {"sb"}} },
    { 38, "union_aliasing", call_38, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"b0"}, {"z"}} },
    { 39, "union_partial_byte_overwrite", call_39, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"b0"}, {"b1"}} },
    { 40, "bitfield_isolation", call_40, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"lo"}, {"hi"}} },
    { 41, "bitfield_overwrite", call_41, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"lo"}, {"hi"}} },
    { 42, "byte_copy_loop", call_42, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"d0"}, {"d1"}} },
    { 43, "overlap_shift_array", call_43, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 3, {{"a0"}, {"a1"}, {"a2"}} },
    { 44, "array_of_structs_tainted_idx", call_44, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 1, 1}}, 2, {{"y"}, {"z"}} },
    { 45, "call_direct_prop", call_45, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 46, "call_ptr_mutate", call_46, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"x"}, {"z"}} },
    { 47, "call_under_tainted_branch", call_47, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 48, "call_memexec_two_calls", call_48, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"r1"}, {"r2"}} },
    { 49, "call_memexec_global", call_49, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"r1"}, {"r2"}} },
    { 50, "call_direct_recursion", call_50, 2, {{"pub", P_PUB, 1, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 51, "call_recursion_ptr_mutate", call_51, 2, {{"pub", P_PUB, 1, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"x"}, {"z"}} },
    { 52, "call_mutual_rec_and_chain", call_52, 2, {{"pub", P_PUB, 1, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 3, {{"y"}, {"w"}, {"z"}} },
    { 53, "edge_same_const_both_branches", call_53, 2, {{"pub", P_PUB, 0, 1, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"z"}} },
    { 54, "edge_overwrite_after_join", call_54, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"y"}, {"w"}} },
    { 55, "edge_ctrl_scope_exit", call_55, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"x"}, {"z"}} },
    { 56, "edge_seq_independent_ifs", call_56, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"a"}, {"b"}} },
    { 57, "edge_static_local_retain", call_57, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"r1"}, {"r2"}} },
    { 58, "edge_loop_accum_vs_counter", call_58, 2, {{"pub", P_PUB, 1, 3, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"acc"}, {"cnt"}} },
    { 59, "edge_conditional_swap", call_59, 2, {{"pub", P_PUB, 0, 2, 1}, {"sec", P_TAINT, 0, 3, 1}}, 2, {{"a"}, {"b"}} },
    { 60, "edge_bitpack_high_low", call_60, 2, {{"pub", P_PUB, 0, 3, 1}, {"sec", P_TAINT, 0, 3, 1}}, 3, {{"packed"}, {"lo"}, {"hi"}} }
};

typedef struct {
    int point;
    const char *name;
    int seen_for_pub;
    unsigned long long first_val;
    int differs;
} snap_track_t;

static unsigned long long g_total_records = 0;

static void run_taint_sweep(
    const prog_desc_t *p,
    int idx,
    arg_t *args,
    int *obs_seen,
    unsigned long long *obs_first,
    int *obs_diff,
    snap_track_t *snaps,
    int *nsnaps
) {
    int k;
    while (idx < p->nparams && p->params[idx].tainted == P_PUB) {
        idx++;
    }
    if (idx >= p->nparams) {
        g_snap_n = 0;
        g_snap_overflow = 0;
        for (k = 0; k < p->nobs; k++) {
            g_obs_val[k] = 0;
            g_obs_tag[k] = 0;
        }
        p->call(args);
        if (g_snap_overflow) {
            fprintf(stderr, "ERROR: snap overflow in prog %d\n", p->id);
            return;
        }
        for (k = 0; k < g_snap_n; k++) {
            int j;
            int found = -1;
            printf("S %d %d", p->id, g_snap_point[k]);
            for (j = 0; j < p->nparams; j++) {
                printf(" %lld", args[j].i);
            }
            printf(" | %s=%llx\n", g_snap_name[k], g_snap_val[k]);
            g_total_records++;

            for (j = 0; j < *nsnaps; j++) {
                if (snaps[j].point == g_snap_point[k] &&
                    strcmp(snaps[j].name, g_snap_name[k]) == 0) {
                    found = j;
                    break;
                }
            }
            if (found < 0 && *nsnaps < MAX_SNAP_KEYS) {
                found = *nsnaps;
                snaps[found].point = g_snap_point[k];
                snaps[found].name = g_snap_name[k];
                snaps[found].seen_for_pub = 0;
                snaps[found].first_val = 0;
                snaps[found].differs = 0;
                (*nsnaps)++;
            }
            if (found >= 0) {
                if (!snaps[found].seen_for_pub) {
                    snaps[found].seen_for_pub = 1;
                    snaps[found].first_val = g_snap_val[k];
                } else if (snaps[found].first_val != g_snap_val[k]) {
                    snaps[found].differs = 1;
                }
            }
        }
        printf("R %d", p->id);
        for (k = 0; k < p->nparams; k++) {
            printf(" %lld", args[k].i);
        }
        printf(" |");
        for (k = 0; k < p->nobs; k++) {
            printf(" %s=%llx", p->obs[k].name, g_obs_val[k]);
            if (!obs_seen[k]) {
                obs_seen[k] = 1;
                obs_first[k] = g_obs_val[k];
            } else if (obs_first[k] != g_obs_val[k]) {
                obs_diff[k] = 1;
            }
        }
        printf("\n");
        g_total_records++;
        return;
    }

    {
        long long v;
        for (v = p->params[idx].lo; v <= p->params[idx].hi; v += p->params[idx].step) {
            args[idx].i = v;
            run_taint_sweep(p, idx + 1, args, obs_seen, obs_first, obs_diff, snaps, nsnaps);
        }
    }
}

static void run_pub_sweep(
    const prog_desc_t *p,
    int idx,
    arg_t *args,
    int *obs_diff,
    snap_track_t *snaps,
    int *nsnaps
) {
    int k;
    while (idx < p->nparams && p->params[idx].tainted == P_TAINT) {
        idx++;
    }
    if (idx >= p->nparams) {
        int obs_seen[MAXO];
        unsigned long long obs_first[MAXO];
        for (k = 0; k < MAXO; k++) {
            obs_seen[k] = 0;
            obs_first[k] = 0;
        }
        for (k = 0; k < *nsnaps; k++) {
            snaps[k].seen_for_pub = 0;
        }
        run_taint_sweep(p, 0, args, obs_seen, obs_first, obs_diff, snaps, nsnaps);
        return;
    }

    {
        long long v;
        for (v = p->params[idx].lo; v <= p->params[idx].hi; v += p->params[idx].step) {
            args[idx].i = v;
            run_pub_sweep(p, idx + 1, args, obs_diff, snaps, nsnaps);
        }
    }
}

int main(void) {
    size_t i;
    size_t nprogs = sizeof(PROGS) / sizeof(PROGS[0]);
    for (i = 0; i < nprogs; i++) {
        const prog_desc_t *p = &PROGS[i];
        arg_t args[MAXP];
        int obs_diff[MAXO];
        snap_track_t snaps[MAX_SNAP_KEYS];
        int nsnaps = 0;
        int k;
        for (k = 0; k < MAXP; k++) {
            args[k].i = 0;
        }
        for (k = 0; k < MAXO; k++) {
            obs_diff[k] = 0;
        }
        run_pub_sweep(p, 0, args, obs_diff, snaps, &nsnaps);
        for (k = 0; k < nsnaps; k++) {
            printf("P %d %d %s %d\n", p->id, snaps[k].point, snaps[k].name, snaps[k].differs);
            g_total_records++;
        }
        for (k = 0; k < p->nobs; k++) {
            printf("P %d 0 %s %d\n", p->id, p->obs[k].name, obs_diff[k]);
            g_total_records++;
        }
    }
    printf("TOTAL %llu\n", g_total_records);
    return 0;
}
