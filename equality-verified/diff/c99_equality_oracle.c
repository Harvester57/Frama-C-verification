/* Real C99 ground-truth oracle for Equality_core verification.

   Purpose
   -------
   This file holds 84 small, strictly UB-free C99 programs exercising the
   "equality" abstract domain of Frama-C Eva (syntactic equalities between
   lvalues and expressions, transitive closures, pointer dereferences,
   address-of expressions, bitfields, IEEE-754 floating-point values,
   signed/unsigned casts, volatile variables, aliasing writes, replacement
   in Equality.Set.remove, loops, and interprocedural/recursive calls).

   Build contract: gcc and clang, -std=c99 -O2 / -O0 -Wall -Wextra -Werror;
   the four binaries print byte-identical output. No arguments, no input, no
   environment dependence, no pointer value printed (only byte offsets).
   <stdint.h> is included first, for the fixed-width type names used by the
   bodies; <stdio.h> and <string.h> are included only by the driver, after
   the last program.

   Program grammar (everything a probe needs is between the markers)
   -----------------------------------------------------------------
     / * HELPERS-BEGIN * / ... / * HELPERS-END * /
     / * PROG-BEGIN id=<n> name=<ident> * /
     / * IN <param> <lo> <hi> * /          one per parameter, in parameter order
     / * OBS <name> <kind> * /             one per observed local, in slot order
     static void prog_<n>(<T0> <param0>, ..., <Tk> <paramk>)
     {
         <declarations>
         <statements, among them SNAP(<point>, <name>); lines>
         / * EPILOGUE * /
         OBSERVE(0, <name0>);
         ...
         OBSERVE(m, <namem>);
     }
     / * PROG-END id=<n> * /

   Output format
   -------------
   One line per execution of a snapshot point:
     S <id> <point> <in0> ... <ink> | <name>=<hex>
   and one line per concrete run:
     R <id> <in0> ... <ink> | <name0>=<hex0> ... <namem>=<hexm>
   The last line is "TOTAL <records>", the number of S and R lines. */

#include <stdint.h>

#define MAXP 4
#define MAXO 8
#define SNAP_CAP 4096

/* ------------------------------------------------------------------------
   Observation and snapshot records (file scope) and the three macros
   ------------------------------------------------------------------------ */

static unsigned long long g_obs_val[MAXO];
static unsigned long long g_obs_base[MAXO];
static unsigned long long g_obs_size[MAXO];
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

#define OBSERVE_BASE(slot, array)                                \
    do {                                                         \
        g_obs_base[(slot)] = (unsigned long long)(array);        \
        g_obs_size[(slot)] = (unsigned long long)sizeof(array);  \
        g_obs_tag[(slot)] = g_obs_tag[(slot)] + 2;               \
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

/* ------------------------------------------------------------------------
   Driver table types
   ------------------------------------------------------------------------ */

typedef struct {
    long long i;
    unsigned long long u;
} arg_t;

enum { P_S, P_U };
enum { K_INT, K_UINT, K_LONG, K_ULONG, K_OFS };

typedef struct {
    const char *name;
    int kind;
    unsigned long long lo;
    unsigned long long hi;
} param_desc_t;

typedef struct {
    const char *name;
    int kind;
    const char *array;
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

#define PS(name, lo, hi) \
    {name, P_S, (unsigned long long)(long long)(lo), (unsigned long long)(long long)(hi)}
#define PU(name, lo, hi) {name, P_U, lo, hi}

/* HELPERS-BEGIN */
typedef struct {
    int32_t x;
    int32_t y;
    int32_t z;
} pair3_t;

typedef struct {
    uint32_t a : 3;
    int32_t b : 3;
    uint32_t c : 5;
} bf_t;

typedef union {
    double d;
    uint64_t u;
} f64_bits_t;

typedef union {
    float f;
    uint32_t u;
} f32_bits_t;

static int32_t g_shared = 0;

static int32_t helper_id(int32_t v)
{
    int32_t t = v;
    return t;
}

static int32_t helper_add(int32_t a, int32_t b)
{
    int32_t s = a + b;
    return s;
}

static void helper_bump_ptr(int32_t *p)
{
    *p = *p + 1;
}

static void helper_write_ptr(int32_t *p, int32_t val)
{
    *p = val;
}

static void helper_bump_global(int32_t delta)
{
    g_shared = g_shared + delta;
}

static int32_t helper_rec_sum(int32_t n, int32_t x)
{
    int32_t local = x;
    if (n > 0) {
        int32_t r = helper_rec_sum(n - 1, x);
        return r + local;
    }
    return local;
}

static int32_t helper_rec_mut(int32_t n, int32_t v, int32_t *p)
{
    int32_t x = v;
    int32_t y = x;
    if (n > 0) {
        (void)helper_rec_mut(n - 1, v, &x);
        return x - y;
    }
    *p = 99;
    return 0;
}

static int32_t helper_mut_b(int32_t n, int32_t v, int32_t *p);

static int32_t helper_mut_a(int32_t n, int32_t v, int32_t *p)
{
    int32_t x = v;
    int32_t y = x;
    if (n > 0) {
        (void)helper_mut_b(n - 1, v, &x);
        return x - y;
    }
    *p = 77;
    return 0;
}

static int32_t helper_mut_b(int32_t n, int32_t v, int32_t *p)
{
    return helper_mut_a(n, v, p);
}
/* HELPERS-END */

/* ========================================================================
   Group A (1-10): Scalar equalities and transitive chains
   ======================================================================== */

/* PROG-BEGIN id=1 name=scalar_copy_diff */
/* IN x -10 10 */
/* OBS y int */
/* OBS diff int */
static void prog_1(int32_t x)
{
    int32_t y = x;
    int32_t diff = x - y;
    SNAP(1, y);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, diff);
}
/* PROG-END id=1 */
static void call_1(const arg_t *v) { prog_1((int32_t)v[0].i); }
static const prog_desc_t desc_1 = {
    1, "scalar_copy_diff", call_1,
    1, {PS("x", -10LL, 10LL)},
    2, {{"y", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=2 name=transitive_chain4 */
/* IN x -8 8 */
/* OBS d int */
/* OBS diff int */
static void prog_2(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    int32_t c = b;
    int32_t d = c;
    int32_t diff = d - x;
    SNAP(1, d);
    /* EPILOGUE */
    OBSERVE(0, d);
    OBSERVE(1, diff);
}
/* PROG-END id=2 */
static void call_2(const arg_t *v) { prog_2((int32_t)v[0].i); }
static const prog_desc_t desc_2 = {
    2, "transitive_chain4", call_2,
    1, {PS("x", -8LL, 8LL)},
    2, {{"d", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=3 name=expr_eq_reuse */
/* IN x -10 10 */
/* OBS y int */
/* OBS z int */
/* OBS diff int */
static void prog_3(int32_t x)
{
    int32_t y = x + 3;
    int32_t z = x + 3;
    int32_t diff = y - z;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, z);
    OBSERVE(2, diff);
}
/* PROG-END id=3 */
static void call_3(const arg_t *v) { prog_3((int32_t)v[0].i); }
static const prog_desc_t desc_3 = {
    3, "expr_eq_reuse", call_3,
    1, {PS("x", -10LL, 10LL)},
    3, {{"y", K_INT, 0}, {"z", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=4 name=assume_eq_branch */
/* IN x -5 5 */
/* IN y -5 5 */
/* OBS diff int */
/* OBS hit int */
static void prog_4(int32_t x, int32_t y)
{
    int32_t diff = 1;
    int32_t hit = 0;
    if (x == y) {
        diff = x - y;
        hit = 1;
        SNAP(1, diff);
    }
    /* EPILOGUE */
    OBSERVE(0, diff);
    OBSERVE(1, hit);
}
/* PROG-END id=4 */
static void call_4(const arg_t *v) { prog_4((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_4 = {
    4, "assume_eq_branch", call_4,
    2, {PS("x", -5LL, 5LL), PS("y", -5LL, 5LL)},
    2, {{"diff", K_INT, 0}, {"hit", K_INT, 0}}
};

/* PROG-BEGIN id=5 name=assume_ne_else */
/* IN x -5 5 */
/* IN y -5 5 */
/* OBS diff int */
static void prog_5(int32_t x, int32_t y)
{
    int32_t diff = 9;
    if (x != y) {
        diff = 1;
    } else {
        diff = x - y;
        SNAP(1, diff);
    }
    /* EPILOGUE */
    OBSERVE(0, diff);
}
/* PROG-END id=5 */
static void call_5(const arg_t *v) { prog_5((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_5 = {
    5, "assume_ne_else", call_5,
    2, {PS("x", -5LL, 5LL), PS("y", -5LL, 5LL)},
    1, {{"diff", K_INT, 0}}
};

/* PROG-BEGIN id=6 name=diamond_preserved */
/* IN x -6 6 */
/* IN c 0 1 */
/* OBS y int */
/* OBS diff int */
static void prog_6(int32_t x, int32_t c)
{
    int32_t y = x;
    int32_t z = 0;
    if (c != 0) {
        z = y + 1;
    } else {
        z = y - 1;
    }
    int32_t diff = x - y + (z - z);
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, diff);
}
/* PROG-END id=6 */
static void call_6(const arg_t *v) { prog_6((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_6 = {
    6, "diamond_preserved", call_6,
    2, {PS("x", -6LL, 6LL), PS("c", 0LL, 1LL)},
    2, {{"y", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=7 name=diamond_broken_one_branch */
/* IN x -6 6 */
/* IN c 0 1 */
/* OBS y int */
/* OBS diff int */
static void prog_7(int32_t x, int32_t c)
{
    int32_t y = x;
    if (c != 0) {
        y = y + 2;
    }
    int32_t diff = y - x;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, diff);
}
/* PROG-END id=7 */
static void call_7(const arg_t *v) { prog_7((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_7 = {
    7, "diamond_broken_one_branch", call_7,
    2, {PS("x", -6LL, 6LL), PS("c", 0LL, 1LL)},
    2, {{"y", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=8 name=kill_middle_of_chain */
/* IN x -6 6 */
/* OBS a int */
/* OBS c int */
/* OBS diff int */
static void prog_8(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    int32_t c = b;
    b = 42;
    int32_t diff = c - a;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, c);
    OBSERVE(2, diff);
}
/* PROG-END id=8 */
static void call_8(const arg_t *v) { prog_8((int32_t)v[0].i); }
static const prog_desc_t desc_8 = {
    8, "kill_middle_of_chain", call_8,
    1, {PS("x", -6LL, 6LL)},
    3, {{"a", K_INT, 0}, {"c", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=9 name=self_assign_invalidates */
/* IN x -6 6 */
/* OBS a int */
/* OBS b int */
static void prog_9(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    a = a + 1;
    SNAP(1, a);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=9 */
static void call_9(const arg_t *v) { prog_9((int32_t)v[0].i); }
static const prog_desc_t desc_9 = {
    9, "self_assign_invalidates", call_9,
    1, {PS("x", -6LL, 6LL)},
    2, {{"a", K_INT, 0}, {"b", K_INT, 0}}
};

/* PROG-BEGIN id=10 name=swap_via_temp */
/* IN x -5 5 */
/* IN y -5 5 */
/* OBS a int */
/* OBS b int */
static void prog_10(int32_t x, int32_t y)
{
    int32_t a = x;
    int32_t b = y;
    int32_t t = a;
    a = b;
    b = t;
    SNAP(1, a);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=10 */
static void call_10(const arg_t *v) { prog_10((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_10 = {
    10, "swap_via_temp", call_10,
    2, {PS("x", -5LL, 5LL), PS("y", -5LL, 5LL)},
    2, {{"a", K_INT, 0}, {"b", K_INT, 0}}
};

/* ========================================================================
   Group B (11-18): Pointer derefs and aliasing writes
   ======================================================================== */

/* PROG-BEGIN id=11 name=ptr_deref_eq */
/* IN x -8 8 */
/* OBS r int */
/* OBS diff int */
static void prog_11(int32_t x)
{
    int32_t a = x;
    int32_t *p = &a;
    int32_t r = *p;
    int32_t diff = r - a;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, diff);
}
/* PROG-END id=11 */
static void call_11(const arg_t *v) { prog_11((int32_t)v[0].i); }
static const prog_desc_t desc_11 = {
    11, "ptr_deref_eq", call_11,
    1, {PS("x", -8LL, 8LL)},
    2, {{"r", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=12 name=ptr_alias_write_kills */
/* IN x -8 8 */
/* OBS a int */
/* OBS b int */
/* OBS diff int */
static void prog_12(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    int32_t *p = &a;
    *p = 50;
    int32_t diff = a - b;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
    OBSERVE(2, diff);
}
/* PROG-END id=12 */
static void call_12(const arg_t *v) { prog_12((int32_t)v[0].i); }
static const prog_desc_t desc_12 = {
    12, "ptr_alias_write_kills", call_12,
    1, {PS("x", -8LL, 8LL)},
    3, {{"a", K_INT, 0}, {"b", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=13 name=imprecise_ptr_write_kills */
/* IN x -5 5 */
/* IN c 0 1 */
/* OBS a int */
/* OBS b int */
/* OBS y int */
static void prog_13(int32_t x, int32_t c)
{
    int32_t a = x;
    int32_t b = x;
    int32_t y = a;
    int32_t *p = (c != 0) ? &a : &b;
    *p = 77;
    SNAP(1, a);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
    OBSERVE(2, y);
}
/* PROG-END id=13 */
static void call_13(const arg_t *v) { prog_13((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_13 = {
    13, "imprecise_ptr_write_kills", call_13,
    2, {PS("x", -5LL, 5LL), PS("c", 0LL, 1LL)},
    3, {{"a", K_INT, 0}, {"b", K_INT, 0}, {"y", K_INT, 0}}
};

/* PROG-BEGIN id=14 name=ptr_copy_deref_retarget */
/* IN x -5 5 */
/* IN y -5 5 */
/* OBS r int */
/* OBS qv int */
static void prog_14(int32_t x, int32_t y)
{
    int32_t a = x;
    int32_t b = y;
    int32_t *q = &a;
    int32_t *p = q;
    int32_t r = *p;
    p = &b;
    a = 99;
    int32_t qv = *q;
    SNAP(1, r);
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, qv);
}
/* PROG-END id=14 */
static void call_14(const arg_t *v) { prog_14((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_14 = {
    14, "ptr_copy_deref_retarget", call_14,
    2, {PS("x", -5LL, 5LL), PS("y", -5LL, 5LL)},
    2, {{"r", K_INT, 0}, {"qv", K_INT, 0}}
};

/* PROG-BEGIN id=15 name=ptr_to_ptr_deref */
/* IN x -6 6 */
/* OBS r int */
/* OBS a int */
static void prog_15(int32_t x)
{
    int32_t a = x;
    int32_t *p = &a;
    int32_t **pp = &p;
    int32_t r = **pp;
    **pp = r + 5;
    SNAP(1, a);
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, a);
}
/* PROG-END id=15 */
static void call_15(const arg_t *v) { prog_15((int32_t)v[0].i); }
static const prog_desc_t desc_15 = {
    15, "ptr_to_ptr_deref", call_15,
    1, {PS("x", -6LL, 6LL)},
    2, {{"r", K_INT, 0}, {"a", K_INT, 0}}
};

/* PROG-BEGIN id=16 name=array_elem_alias */
/* IN i 0 3 */
/* IN j 0 3 */
/* OBS v0 int */
/* OBS v1 int */
static void prog_16(int32_t i, int32_t j)
{
    int32_t a[4] = {10, 20, 30, 40};
    int32_t v0 = a[i];
    a[j] = 99;
    int32_t v1 = a[i];
    SNAP(1, v1);
    /* EPILOGUE */
    OBSERVE(0, v0);
    OBSERVE(1, v1);
}
/* PROG-END id=16 */
static void call_16(const arg_t *v) { prog_16((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_16 = {
    16, "array_elem_alias", call_16,
    2, {PS("i", 0LL, 3LL), PS("j", 0LL, 3LL)},
    2, {{"v0", K_INT, 0}, {"v1", K_INT, 0}}
};

/* PROG-BEGIN id=17 name=ptr_arith_offset_obs */
/* IN i 0 3 */
/* OBS p ofs a */
/* OBS val int */
static void prog_17(int32_t i)
{
    int32_t a[4] = {1, 2, 3, 4};
    int32_t *p = a + i;
    int32_t val = *p;
    SNAP(1, p);
    /* EPILOGUE */
    OBSERVE(0, p);
    OBSERVE_BASE(0, a);
    OBSERVE(1, val);
}
/* PROG-END id=17 */
static void call_17(const arg_t *v) { prog_17((int32_t)v[0].i); }
static const prog_desc_t desc_17 = {
    17, "ptr_arith_offset_obs", call_17,
    1, {PS("i", 0LL, 3LL)},
    2, {{"p", K_OFS, "a"}, {"val", K_INT, 0}}
};

/* PROG-BEGIN id=18 name=ptr_eq_cond */
/* IN i 0 3 */
/* IN j 0 3 */
/* OBS hit int */
/* OBS diff int */
static void prog_18(int32_t i, int32_t j)
{
    int32_t a[4] = {5, 10, 15, 20};
    int32_t *p = &a[i];
    int32_t *q = &a[j];
    int32_t hit = 0;
    int32_t diff = 1;
    if (p == q) {
        hit = 1;
        diff = *p - *q;
        SNAP(1, diff);
    }
    /* EPILOGUE */
    OBSERVE(0, hit);
    OBSERVE(1, diff);
}
/* PROG-END id=18 */
static void call_18(const arg_t *v) { prog_18((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_18 = {
    18, "ptr_eq_cond", call_18,
    2, {PS("i", 0LL, 3LL), PS("j", 0LL, 3LL)},
    2, {{"hit", K_INT, 0}, {"diff", K_INT, 0}}
};

/* ========================================================================
   Group C (19-26): &a[i], &p->f, StartOf m[i] address-of expressions
   ======================================================================== */

/* PROG-BEGIN id=19 name=addr_array_index_inc */
/* IN k 0 2 */
/* OBS eq int */
/* OBS vp int */
/* OBS vq int */
static void prog_19(int32_t k)
{
    int32_t a[4] = {10, 20, 30, 40};
    int32_t i = k;
    int32_t *p = &a[i];
    i = i + 1;
    int32_t *q = &a[i];
    int32_t eq = (p == q) ? 1 : 0;
    int32_t vp = *p;
    int32_t vq = *q;
    SNAP(1, eq);
    /* EPILOGUE */
    OBSERVE(0, eq);
    OBSERVE(1, vp);
    OBSERVE(2, vq);
}
/* PROG-END id=19 */
static void call_19(const arg_t *v) { prog_19((int32_t)v[0].i); }
static const prog_desc_t desc_19 = {
    19, "addr_array_index_inc", call_19,
    1, {PS("k", 0LL, 2LL)},
    3, {{"eq", K_INT, 0}, {"vp", K_INT, 0}, {"vq", K_INT, 0}}
};

/* PROG-BEGIN id=20 name=addr_array_index_dec */
/* IN k 1 3 */
/* OBS eq int */
/* OBS vp int */
/* OBS vq int */
static void prog_20(int32_t k)
{
    int32_t a[4] = {11, 22, 33, 44};
    int32_t i = k;
    int32_t *p = &a[i];
    i = i - 1;
    int32_t *q = &a[i];
    int32_t eq = (p == q) ? 1 : 0;
    int32_t vp = *p;
    int32_t vq = *q;
    SNAP(1, eq);
    /* EPILOGUE */
    OBSERVE(0, eq);
    OBSERVE(1, vp);
    OBSERVE(2, vq);
}
/* PROG-END id=20 */
static void call_20(const arg_t *v) { prog_20((int32_t)v[0].i); }
static const prog_desc_t desc_20 = {
    20, "addr_array_index_dec", call_20,
    1, {PS("k", 1LL, 3LL)},
    3, {{"eq", K_INT, 0}, {"vp", K_INT, 0}, {"vq", K_INT, 0}}
};

/* PROG-BEGIN id=21 name=addr_struct_field_retarget */
/* IN c 0 1 */
/* OBS eq int */
/* OBS vp int */
/* OBS vq int */
static void prog_21(int32_t c)
{
    pair3_t s1 = {1, 2, 3};
    pair3_t s2 = {4, 5, 6};
    pair3_t s3 = {7, 8, 9};
    pair3_t *ptr = (c != 0) ? &s1 : &s2;
    int32_t *p = &ptr->y;
    ptr = &s3;
    int32_t *q = &ptr->y;
    int32_t eq = (p == q) ? 1 : 0;
    int32_t vp = *p;
    int32_t vq = *q;
    SNAP(1, eq);
    /* EPILOGUE */
    OBSERVE(0, eq);
    OBSERVE(1, vp);
    OBSERVE(2, vq);
}
/* PROG-END id=21 */
static void call_21(const arg_t *v) { prog_21((int32_t)v[0].i); }
static const prog_desc_t desc_21 = {
    21, "addr_struct_field_retarget", call_21,
    1, {PS("c", 0LL, 1LL)},
    3, {{"eq", K_INT, 0}, {"vp", K_INT, 0}, {"vq", K_INT, 0}}
};

/* PROG-BEGIN id=22 name=startof_2d_index_inc */
/* IN k 0 1 */
/* OBS eq int */
/* OBS vp int */
/* OBS vq int */
static void prog_22(int32_t k)
{
    int32_t m[3][2] = {{1, 2}, {3, 4}, {5, 6}};
    int32_t i = k;
    int32_t *p = m[i];
    i = i + 1;
    int32_t *q = m[i];
    int32_t eq = (p == q) ? 1 : 0;
    int32_t vp = *p;
    int32_t vq = *q;
    SNAP(1, eq);
    /* EPILOGUE */
    OBSERVE(0, eq);
    OBSERVE(1, vp);
    OBSERVE(2, vq);
}
/* PROG-END id=22 */
static void call_22(const arg_t *v) { prog_22((int32_t)v[0].i); }
static const prog_desc_t desc_22 = {
    22, "startof_2d_index_inc", call_22,
    1, {PS("k", 0LL, 1LL)},
    3, {{"eq", K_INT, 0}, {"vp", K_INT, 0}, {"vq", K_INT, 0}}
};

/* PROG-BEGIN id=23 name=addr_array_field_index */
/* IN k 0 1 */
/* OBS eq int */
/* OBS vp int */
/* OBS vq int */
static void prog_23(int32_t k)
{
    pair3_t arr[3] = {{1, 2, 3}, {4, 5, 6}, {7, 8, 9}};
    int32_t i = k;
    int32_t *p = &arr[i].z;
    i = i + 1;
    int32_t *q = &arr[i].z;
    int32_t eq = (p == q) ? 1 : 0;
    int32_t vp = *p;
    int32_t vq = *q;
    SNAP(1, eq);
    /* EPILOGUE */
    OBSERVE(0, eq);
    OBSERVE(1, vp);
    OBSERVE(2, vq);
}
/* PROG-END id=23 */
static void call_23(const arg_t *v) { prog_23((int32_t)v[0].i); }
static const prog_desc_t desc_23 = {
    23, "addr_array_field_index", call_23,
    1, {PS("k", 0LL, 1LL)},
    3, {{"eq", K_INT, 0}, {"vp", K_INT, 0}, {"vq", K_INT, 0}}
};

/* PROG-BEGIN id=24 name=addr_array_index_stable */
/* IN k 0 3 */
/* OBS eq int */
/* OBS p ofs a */
static void prog_24(int32_t k)
{
    int32_t a[4] = {10, 20, 30, 40};
    int32_t i = k;
    int32_t *p = &a[i];
    int32_t *q = &a[i];
    int32_t eq = (p == q) ? 1 : 0;
    SNAP(1, eq);
    /* EPILOGUE */
    OBSERVE(0, eq);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=24 */
static void call_24(const arg_t *v) { prog_24((int32_t)v[0].i); }
static const prog_desc_t desc_24 = {
    24, "addr_array_index_stable", call_24,
    1, {PS("k", 0LL, 3LL)},
    2, {{"eq", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* PROG-BEGIN id=25 name=addr_scalar_stable_on_write */
/* IN x -5 5 */
/* OBS eq int */
/* OBS val int */
static void prog_25(int32_t x)
{
    int32_t a = x;
    int32_t *p = &a;
    a = a + 7;
    int32_t *q = &a;
    int32_t eq = (p == q) ? 1 : 0;
    int32_t val = *p;
    SNAP(1, val);
    /* EPILOGUE */
    OBSERVE(0, eq);
    OBSERVE(1, val);
}
/* PROG-END id=25 */
static void call_25(const arg_t *v) { prog_25((int32_t)v[0].i); }
static const prog_desc_t desc_25 = {
    25, "addr_scalar_stable_on_write", call_25,
    1, {PS("x", -5LL, 5LL)},
    2, {{"eq", K_INT, 0}, {"val", K_INT, 0}}
};

/* PROG-BEGIN id=26 name=addr_ptr_deref_nested */
/* IN c 0 1 */
/* OBS eq int */
/* OBS vp int */
static void prog_26(int32_t c)
{
    int32_t a[4] = {10, 20, 30, 40};
    int32_t *base = (c != 0) ? &a[0] : &a[1];
    int32_t *p = &base[1];
    base = &a[2];
    int32_t *q = &base[1];
    int32_t eq = (p == q) ? 1 : 0;
    int32_t vp = *p;
    SNAP(1, eq);
    /* EPILOGUE */
    OBSERVE(0, eq);
    OBSERVE(1, vp);
}
/* PROG-END id=26 */
static void call_26(const arg_t *v) { prog_26((int32_t)v[0].i); }
static const prog_desc_t desc_26 = {
    26, "addr_ptr_deref_nested", call_26,
    1, {PS("c", 0LL, 1LL)},
    2, {{"eq", K_INT, 0}, {"vp", K_INT, 0}}
};

/* ========================================================================
   Group D (27-34): Bitfields
   ======================================================================== */

/* PROG-BEGIN id=27 name=bf_unsigned_trunc */
/* IN x 0 15 */
/* OBS r1 uint */
/* OBS r2 uint */
/* OBS eq int */
static void prog_27(uint32_t x)
{
    bf_t s = {0, 0, 0};
    s.a = x;
    uint32_t r1 = s.a;
    uint32_t r2 = x;
    int32_t eq = (s.a == x) ? 1 : 0;
    SNAP(1, r1);
    /* EPILOGUE */
    OBSERVE(0, r1);
    OBSERVE(1, r2);
    OBSERVE(2, eq);
}
/* PROG-END id=27 */
static void call_27(const arg_t *v) { prog_27((uint32_t)v[0].u); }
static const prog_desc_t desc_27 = {
    27, "bf_unsigned_trunc", call_27,
    1, {PU("x", 0ULL, 15ULL)},
    3, {{"r1", K_UINT, 0}, {"r2", K_UINT, 0}, {"eq", K_INT, 0}}
};

/* PROG-BEGIN id=28 name=bf_unsigned_branch_ge8 */
/* IN x 0 15 */
/* OBS r1 uint */
/* OBS hit int */
static void prog_28(uint32_t x)
{
    bf_t s = {0, 0, 0};
    s.a = x;
    uint32_t r1 = s.a;
    int32_t hit = 0;
    if (x >= 8U) {
        hit = 1;
        r1 = s.a;
        SNAP(1, r1);
    }
    /* EPILOGUE */
    OBSERVE(0, r1);
    OBSERVE(1, hit);
}
/* PROG-END id=28 */
static void call_28(const arg_t *v) { prog_28((uint32_t)v[0].u); }
static const prog_desc_t desc_28 = {
    28, "bf_unsigned_branch_ge8", call_28,
    1, {PU("x", 0ULL, 15ULL)},
    2, {{"r1", K_UINT, 0}, {"hit", K_INT, 0}}
};

/* PROG-BEGIN id=29 name=bf_signed_trunc */
/* IN x -4 7 */
/* OBS r1 int */
/* OBS r2 int */
static void prog_29(int32_t x)
{
    bf_t s = {0, 0, 0};
    s.b = x;
    int32_t r1 = s.b;
    int32_t r2 = x;
    SNAP(1, r1);
    /* EPILOGUE */
    OBSERVE(0, r1);
    OBSERVE(1, r2);
}
/* PROG-END id=29 */
static void call_29(const arg_t *v) { prog_29((int32_t)v[0].i); }
static const prog_desc_t desc_29 = {
    29, "bf_signed_trunc", call_29,
    1, {PS("x", -4LL, 7LL)},
    2, {{"r1", K_INT, 0}, {"r2", K_INT, 0}}
};

/* PROG-BEGIN id=30 name=bf_copy_same_width */
/* IN x 0 7 */
/* OBS r1 uint */
/* OBS r2 uint */
static void prog_30(uint32_t x)
{
    bf_t s1 = {0, 0, 0};
    bf_t s2 = {0, 0, 0};
    s1.a = x;
    s2.a = s1.a;
    uint32_t r1 = s1.a;
    uint32_t r2 = s2.a;
    SNAP(1, r2);
    /* EPILOGUE */
    OBSERVE(0, r1);
    OBSERVE(1, r2);
}
/* PROG-END id=30 */
static void call_30(const arg_t *v) { prog_30((uint32_t)v[0].u); }
static const prog_desc_t desc_30 = {
    30, "bf_copy_same_width", call_30,
    1, {PU("x", 0ULL, 7ULL)},
    2, {{"r1", K_UINT, 0}, {"r2", K_UINT, 0}}
};

/* PROG-BEGIN id=31 name=bf_wide_to_narrow */
/* IN x 0 31 */
/* OBS r1 uint */
/* OBS r2 uint */
static void prog_31(uint32_t x)
{
    bf_t s = {0, 0, 0};
    s.c = x;
    s.a = s.c;
    uint32_t r1 = s.a;
    uint32_t r2 = s.c;
    SNAP(1, r1);
    /* EPILOGUE */
    OBSERVE(0, r1);
    OBSERVE(1, r2);
}
/* PROG-END id=31 */
static void call_31(const arg_t *v) { prog_31((uint32_t)v[0].u); }
static const prog_desc_t desc_31 = {
    31, "bf_wide_to_narrow", call_31,
    1, {PU("x", 0ULL, 31ULL)},
    2, {{"r1", K_UINT, 0}, {"r2", K_UINT, 0}}
};

/* PROG-BEGIN id=32 name=bf_assume_eq */
/* IN x 0 15 */
/* IN y 0 15 */
/* OBS hit int */
/* OBS r uint */
static void prog_32(uint32_t x, uint32_t y)
{
    bf_t s = {0, 0, 0};
    s.a = x;
    int32_t hit = 0;
    uint32_t r = 0U;
    if (s.a == y) {
        hit = 1;
        r = y;
        SNAP(1, r);
    }
    /* EPILOGUE */
    OBSERVE(0, hit);
    OBSERVE(1, r);
}
/* PROG-END id=32 */
static void call_32(const arg_t *v) { prog_32((uint32_t)v[0].u, (uint32_t)v[1].u); }
static const prog_desc_t desc_32 = {
    32, "bf_assume_eq", call_32,
    2, {PU("x", 0ULL, 15ULL), PU("y", 0ULL, 15ULL)},
    2, {{"hit", K_INT, 0}, {"r", K_UINT, 0}}
};

/* PROG-BEGIN id=33 name=bf_adjacent_write_independent */
/* IN x 0 7 */
/* IN y 0 31 */
/* OBS ra uint */
/* OBS rc uint */
static void prog_33(uint32_t x, uint32_t y)
{
    bf_t s = {0, 0, 0};
    s.a = x;
    s.c = y;
    uint32_t ra = s.a;
    uint32_t rc = s.c;
    SNAP(1, ra);
    /* EPILOGUE */
    OBSERVE(0, ra);
    OBSERVE(1, rc);
}
/* PROG-END id=33 */
static void call_33(const arg_t *v) { prog_33((uint32_t)v[0].u, (uint32_t)v[1].u); }
static const prog_desc_t desc_33 = {
    33, "bf_adjacent_write_independent", call_33,
    2, {PU("x", 0ULL, 7ULL), PU("y", 0ULL, 31ULL)},
    2, {{"ra", K_UINT, 0}, {"rc", K_UINT, 0}}
};

/* PROG-BEGIN id=34 name=bf_in_loop */
/* IN n 0 12 */
/* OBS ra uint */
/* OBS rc uint */
static void prog_34(uint32_t n)
{
    bf_t s = {0, 0, 0};
    uint32_t i = 0U;
    while (i < n) {
        s.a = i;
        s.c = i;
        i = i + 1U;
    }
    uint32_t ra = s.a;
    uint32_t rc = s.c;
    SNAP(1, ra);
    /* EPILOGUE */
    OBSERVE(0, ra);
    OBSERVE(1, rc);
}
/* PROG-END id=34 */
static void call_34(const arg_t *v) { prog_34((uint32_t)v[0].u); }
static const prog_desc_t desc_34 = {
    34, "bf_in_loop", call_34,
    1, {PU("n", 0ULL, 12ULL)},
    2, {{"ra", K_UINT, 0}, {"rc", K_UINT, 0}}
};

/* ========================================================================
   Group E (35-42): IEEE-754 floating point (+0.0, -0.0, NaN, casts)
   ======================================================================== */

/* PROG-BEGIN id=35 name=f64_signed_zero_eq */
/* IN c 0 1 */
/* OBS hit int */
/* OBS ba ulong */
/* OBS bb ulong */
static void prog_35(int32_t c)
{
    double a = (c != 0) ? -0.0 : -1.0;
    double b = (c != 0) ? 0.0 : 1.0;
    int32_t hit = 0;
    f64_bits_t ua;
    f64_bits_t ub;
    ua.d = a;
    ub.d = b;
    uint64_t ba = ua.u;
    uint64_t bb = ub.u;
    if (a == b) {
        hit = 1;
        ua.d = a;
        ub.d = b;
        ba = ua.u;
        bb = ub.u;
        SNAP(1, hit);
    }
    /* EPILOGUE */
    OBSERVE(0, hit);
    OBSERVE(1, ba);
    OBSERVE(2, bb);
}
/* PROG-END id=35 */
static void call_35(const arg_t *v) { prog_35((int32_t)v[0].i); }
static const prog_desc_t desc_35 = {
    35, "f64_signed_zero_eq", call_35,
    1, {PS("c", 0LL, 1LL)},
    3, {{"hit", K_INT, 0}, {"ba", K_ULONG, 0}, {"bb", K_ULONG, 0}}
};

/* PROG-BEGIN id=36 name=f32_signed_zero_eq */
/* IN c 0 1 */
/* OBS hit int */
/* OBS ba uint */
/* OBS bb uint */
static void prog_36(int32_t c)
{
    float a = (c != 0) ? -0.0f : -1.0f;
    float b = (c != 0) ? 0.0f : 1.0f;
    int32_t hit = 0;
    f32_bits_t ua;
    f32_bits_t ub;
    ua.f = a;
    ub.f = b;
    uint32_t ba = ua.u;
    uint32_t bb = ub.u;
    if (a == b) {
        hit = 1;
        ua.f = a;
        ub.f = b;
        ba = ua.u;
        bb = ub.u;
        SNAP(1, hit);
    }
    /* EPILOGUE */
    OBSERVE(0, hit);
    OBSERVE(1, ba);
    OBSERVE(2, bb);
}
/* PROG-END id=36 */
static void call_36(const arg_t *v) { prog_36((int32_t)v[0].i); }
static const prog_desc_t desc_36 = {
    36, "f32_signed_zero_eq", call_36,
    1, {PS("c", 0LL, 1LL)},
    3, {{"hit", K_INT, 0}, {"ba", K_UINT, 0}, {"bb", K_UINT, 0}}
};

/* PROG-BEGIN id=37 name=f64_copy_preserves_neg_zero */
/* IN c 0 1 */
/* OBS ba ulong */
/* OBS bb ulong */
static void prog_37(int32_t c)
{
    double a = (c != 0) ? -0.0 : 2.5;
    double b = a;
    f64_bits_t ua;
    f64_bits_t ub;
    ua.d = a;
    ub.d = b;
    uint64_t ba = ua.u;
    uint64_t bb = ub.u;
    SNAP(1, ba);
    /* EPILOGUE */
    OBSERVE(0, ba);
    OBSERVE(1, bb);
}
/* PROG-END id=37 */
static void call_37(const arg_t *v) { prog_37((int32_t)v[0].i); }
static const prog_desc_t desc_37 = {
    37, "f64_copy_preserves_neg_zero", call_37,
    1, {PS("c", 0LL, 1LL)},
    2, {{"ba", K_ULONG, 0}, {"bb", K_ULONG, 0}}
};

/* PROG-BEGIN id=38 name=f64_nan_self_eq_false */
/* IN c 0 1 */
/* OBS eq_self int */
/* OBS ne_self int */
static void prog_38(int32_t c)
{
    f64_bits_t u;
    u.u = (c != 0) ? 0x7ff8000000000000ULL : 0x3ff0000000000000ULL;
    double x = u.d;
    double y = x;
    int32_t eq_self = (x == y) ? 1 : 0;
    int32_t ne_self = (x != y) ? 1 : 0;
    SNAP(1, eq_self);
    /* EPILOGUE */
    OBSERVE(0, eq_self);
    OBSERVE(1, ne_self);
}
/* PROG-END id=38 */
static void call_38(const arg_t *v) { prog_38((int32_t)v[0].i); }
static const prog_desc_t desc_38 = {
    38, "f64_nan_self_eq_false", call_38,
    1, {PS("c", 0LL, 1LL)},
    2, {{"eq_self", K_INT, 0}, {"ne_self", K_INT, 0}}
};

/* PROG-BEGIN id=39 name=f64_sub_same_expr */
/* IN x -5 5 */
/* OBS eq int */
static void prog_39(int32_t x)
{
    double a = (double)x + 0.5;
    double b = a;
    double diff = a - b;
    int32_t eq = (diff == 0.0) ? 1 : 0;
    SNAP(1, eq);
    /* EPILOGUE */
    OBSERVE(0, eq);
}
/* PROG-END id=39 */
static void call_39(const arg_t *v) { prog_39((int32_t)v[0].i); }
static const prog_desc_t desc_39 = {
    39, "f64_sub_same_expr", call_39,
    1, {PS("x", -5LL, 5LL)},
    1, {{"eq", K_INT, 0}}
};

/* PROG-BEGIN id=40 name=f64_to_f32_narrowing */
/* IN x 0 10 */
/* OBS eq int */
/* OBS r int */
static void prog_40(int32_t x)
{
    double d = (double)x + 0.1;
    float f = (float)d;
    int32_t eq = ((double)f == d) ? 1 : 0;
    int32_t r = (int32_t)(f * 10.0f);
    SNAP(1, eq);
    /* EPILOGUE */
    OBSERVE(0, eq);
    OBSERVE(1, r);
}
/* PROG-END id=40 */
static void call_40(const arg_t *v) { prog_40((int32_t)v[0].i); }
static const prog_desc_t desc_40 = {
    40, "f64_to_f32_narrowing", call_40,
    1, {PS("x", 0LL, 10LL)},
    2, {{"eq", K_INT, 0}, {"r", K_INT, 0}}
};

/* PROG-BEGIN id=41 name=f64_assume_ne_zero */
/* IN c 0 2 */
/* OBS hit int */
/* OBS ba ulong */
static void prog_41(int32_t c)
{
    double a = (c == 0) ? -0.0 : ((c == 1) ? 0.0 : 1.0);
    double b = 0.0;
    int32_t hit = 0;
    f64_bits_t ua;
    ua.d = a;
    uint64_t ba = ua.u;
    if (!(a != b)) {
        hit = 1;
        ua.d = a;
        ba = ua.u;
        SNAP(1, hit);
    }
    /* EPILOGUE */
    OBSERVE(0, hit);
    OBSERVE(1, ba);
}
/* PROG-END id=41 */
static void call_41(const arg_t *v) { prog_41((int32_t)v[0].i); }
static const prog_desc_t desc_41 = {
    41, "f64_assume_ne_zero", call_41,
    1, {PS("c", 0LL, 2LL)},
    2, {{"hit", K_INT, 0}, {"ba", K_ULONG, 0}}
};

/* PROG-BEGIN id=42 name=f64_int_roundtrip */
/* IN x -10 10 */
/* OBS y int */
/* OBS diff int */
static void prog_42(int32_t x)
{
    double d = (double)x;
    int32_t y = (int32_t)d;
    int32_t diff = x - y;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, diff);
}
/* PROG-END id=42 */
static void call_42(const arg_t *v) { prog_42((int32_t)v[0].i); }
static const prog_desc_t desc_42 = {
    42, "f64_int_roundtrip", call_42,
    1, {PS("x", -10LL, 10LL)},
    2, {{"y", K_INT, 0}, {"diff", K_INT, 0}}
};

/* ========================================================================
   Group F (43-50): Signed/unsigned casts and integer promotions
   ======================================================================== */

/* PROG-BEGIN id=43 name=cast_s32_to_u32_eq */
/* IN x -4 4 */
/* IN y 0 8 */
/* OBS hit int */
/* OBS rx int */
static void prog_43(int32_t x, uint32_t y)
{
    uint32_t ux = (uint32_t)x;
    int32_t hit = 0;
    int32_t rx = x;
    if (ux == y) {
        hit = 1;
        rx = x;
        SNAP(1, rx);
    }
    /* EPILOGUE */
    OBSERVE(0, hit);
    OBSERVE(1, rx);
}
/* PROG-END id=43 */
static void call_43(const arg_t *v) { prog_43((int32_t)v[0].i, (uint32_t)v[1].u); }
static const prog_desc_t desc_43 = {
    43, "cast_s32_to_u32_eq", call_43,
    2, {PS("x", -4LL, 4LL), PU("y", 0ULL, 8ULL)},
    2, {{"hit", K_INT, 0}, {"rx", K_INT, 0}}
};

/* PROG-BEGIN id=44 name=cast_narrow_u8 */
/* IN x 0 300 */
/* OBS y uint */
/* OBS eq int */
static void prog_44(uint32_t x)
{
    uint8_t b = (uint8_t)x;
    uint32_t y = (uint32_t)b;
    int32_t eq = (y == x) ? 1 : 0;
    SNAP(1, y);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, eq);
}
/* PROG-END id=44 */
static void call_44(const arg_t *v) { prog_44((uint32_t)v[0].u); }
static const prog_desc_t desc_44 = {
    44, "cast_narrow_u8", call_44,
    1, {PU("x", 0ULL, 300ULL)},
    2, {{"y", K_UINT, 0}, {"eq", K_INT, 0}}
};

/* PROG-BEGIN id=45 name=cast_narrow_s8 */
/* IN x -150 150 */
/* OBS y int */
/* OBS eq int */
static void prog_45(int32_t x)
{
    int8_t b = (int8_t)x;
    int32_t y = (int32_t)b;
    int32_t eq = (y == x) ? 1 : 0;
    SNAP(1, y);
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, eq);
}
/* PROG-END id=45 */
static void call_45(const arg_t *v) { prog_45((int32_t)v[0].i); }
static const prog_desc_t desc_45 = {
    45, "cast_narrow_s8", call_45,
    1, {PS("x", -150LL, 150LL)},
    2, {{"y", K_INT, 0}, {"eq", K_INT, 0}}
};

/* PROG-BEGIN id=46 name=cast_s8_u8_compare */
/* IN x -4 4 */
/* OBS s int */
/* OBS u uint */
static void prog_46(int32_t x)
{
    int8_t a = (int8_t)x;
    uint8_t b = (uint8_t)a;
    int32_t s = (int32_t)a;
    uint32_t u = (uint32_t)b;
    SNAP(1, u);
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, u);
}
/* PROG-END id=46 */
static void call_46(const arg_t *v) { prog_46((int32_t)v[0].i); }
static const prog_desc_t desc_46 = {
    46, "cast_s8_u8_compare", call_46,
    1, {PS("x", -4LL, 4LL)},
    2, {{"s", K_INT, 0}, {"u", K_UINT, 0}}
};

/* PROG-BEGIN id=47 name=cast_s16_to_s64 */
/* IN x -20 20 */
/* OBS a long */
/* OBS b long */
/* OBS diff long */
static void prog_47(int32_t x)
{
    int16_t s = (int16_t)x;
    int64_t a = (int64_t)s;
    int64_t b = (int64_t)x;
    int64_t diff = a - b;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
    OBSERVE(2, diff);
}
/* PROG-END id=47 */
static void call_47(const arg_t *v) { prog_47((int32_t)v[0].i); }
static const prog_desc_t desc_47 = {
    47, "cast_s16_to_s64", call_47,
    1, {PS("x", -20LL, 20LL)},
    3, {{"a", K_LONG, 0}, {"b", K_LONG, 0}, {"diff", K_LONG, 0}}
};

/* PROG-BEGIN id=48 name=cast_u32_wrap_eq */
/* IN x 0 10 */
/* OBS a uint */
/* OBS b uint */
static void prog_48(uint32_t x)
{
    uint32_t a = x - 5U;
    uint32_t b = a;
    uint32_t c = b + 5U;
    SNAP(1, c);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, c);
}
/* PROG-END id=48 */
static void call_48(const arg_t *v) { prog_48((uint32_t)v[0].u); }
static const prog_desc_t desc_48 = {
    48, "cast_u32_wrap_eq", call_48,
    1, {PU("x", 0ULL, 10ULL)},
    2, {{"a", K_UINT, 0}, {"c", K_UINT, 0}}
};

/* PROG-BEGIN id=49 name=cast_u64_to_u32 */
/* IN x 0 20 */
/* OBS lo uint */
/* OBS hi ulong */
static void prog_49(uint32_t x)
{
    uint64_t hi = ((uint64_t)x << 32) | (uint64_t)x;
    uint32_t lo = (uint32_t)hi;
    SNAP(1, lo);
    /* EPILOGUE */
    OBSERVE(0, lo);
    OBSERVE(1, hi);
}
/* PROG-END id=49 */
static void call_49(const arg_t *v) { prog_49((uint32_t)v[0].u); }
static const prog_desc_t desc_49 = {
    49, "cast_u64_to_u32", call_49,
    1, {PU("x", 0ULL, 20ULL)},
    2, {{"lo", K_UINT, 0}, {"hi", K_ULONG, 0}}
};

/* PROG-BEGIN id=50 name=cast_signed_neg_unsigned_cmp */
/* IN x -3 3 */
/* OBS cmp int */
/* OBS ux uint */
static void prog_50(int32_t x)
{
    uint32_t ux = (uint32_t)x;
    int32_t cmp = (ux == 4294967295U) ? 1 : 0;
    SNAP(1, cmp);
    /* EPILOGUE */
    OBSERVE(0, cmp);
    OBSERVE(1, ux);
}
/* PROG-END id=50 */
static void call_50(const arg_t *v) { prog_50((int32_t)v[0].i); }
static const prog_desc_t desc_50 = {
    50, "cast_signed_neg_unsigned_cmp", call_50,
    1, {PS("x", -3LL, 3LL)},
    2, {{"cmp", K_INT, 0}, {"ux", K_UINT, 0}}
};

/* ========================================================================
   Group G (51-56): Volatile variables
   ======================================================================== */

/* PROG-BEGIN id=51 name=volatile_two_reads */
/* IN x -5 5 */
/* OBS a int */
/* OBS b int */
static void prog_51(int32_t x)
{
    volatile int32_t v = x;
    int32_t a = v;
    int32_t b = v;
    SNAP(1, a);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=51 */
static void call_51(const arg_t *v) { prog_51((int32_t)v[0].i); }
static const prog_desc_t desc_51 = {
    51, "volatile_two_reads", call_51,
    1, {PS("x", -5LL, 5LL)},
    2, {{"a", K_INT, 0}, {"b", K_INT, 0}}
};

/* PROG-BEGIN id=52 name=volatile_write_read */
/* IN x -5 5 */
/* OBS a int */
/* OBS diff int */
static void prog_52(int32_t x)
{
    volatile int32_t v = 0;
    v = x;
    int32_t a = v;
    int32_t diff = a - x;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, diff);
}
/* PROG-END id=52 */
static void call_52(const arg_t *v) { prog_52((int32_t)v[0].i); }
static const prog_desc_t desc_52 = {
    52, "volatile_write_read", call_52,
    1, {PS("x", -5LL, 5LL)},
    2, {{"a", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=53 name=volatile_assume_eq */
/* IN x -5 5 */
/* IN y -5 5 */
/* OBS hit int */
/* OBS r int */
static void prog_53(int32_t x, int32_t y)
{
    volatile int32_t v = x;
    int32_t hit = 0;
    int32_t r = 0;
    if (v == y) {
        hit = 1;
        r = y;
        SNAP(1, r);
    }
    /* EPILOGUE */
    OBSERVE(0, hit);
    OBSERVE(1, r);
}
/* PROG-END id=53 */
static void call_53(const arg_t *v) { prog_53((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_53 = {
    53, "volatile_assume_eq", call_53,
    2, {PS("x", -5LL, 5LL), PS("y", -5LL, 5LL)},
    2, {{"hit", K_INT, 0}, {"r", K_INT, 0}}
};

/* PROG-BEGIN id=54 name=volatile_ptr_deref */
/* IN x -5 5 */
/* OBS a int */
/* OBS b int */
static void prog_54(int32_t x)
{
    volatile int32_t v = x;
    volatile int32_t *p = &v;
    int32_t a = *p;
    int32_t b = *p;
    SNAP(1, b);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=54 */
static void call_54(const arg_t *v) { prog_54((int32_t)v[0].i); }
static const prog_desc_t desc_54 = {
    54, "volatile_ptr_deref", call_54,
    1, {PS("x", -5LL, 5LL)},
    2, {{"a", K_INT, 0}, {"b", K_INT, 0}}
};

/* PROG-BEGIN id=55 name=volatile_expr_rhs */
/* IN x -5 5 */
/* OBS a int */
/* OBS b int */
static void prog_55(int32_t x)
{
    volatile int32_t v = x;
    int32_t a = v + 1;
    int32_t b = a;
    SNAP(1, b);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=55 */
static void call_55(const arg_t *v) { prog_55((int32_t)v[0].i); }
static const prog_desc_t desc_55 = {
    55, "volatile_expr_rhs", call_55,
    1, {PS("x", -5LL, 5LL)},
    2, {{"a", K_INT, 0}, {"b", K_INT, 0}}
};

/* PROG-BEGIN id=56 name=volatile_in_loop */
/* IN n 0 6 */
/* OBS acc int */
static void prog_56(int32_t n)
{
    volatile int32_t v = 1;
    int32_t acc = 0;
    int32_t i = 0;
    while (i < n) {
        int32_t t = v;
        acc = acc + t;
        i = i + 1;
    }
    SNAP(1, acc);
    /* EPILOGUE */
    OBSERVE(0, acc);
}
/* PROG-END id=56 */
static void call_56(const arg_t *v) { prog_56((int32_t)v[0].i); }
static const prog_desc_t desc_56 = {
    56, "volatile_in_loop", call_56,
    1, {PS("n", 0LL, 6LL)},
    1, {{"acc", K_INT, 0}}
};

/* ========================================================================
   Group H (57-64): Replacement in Equality.Set.remove and expression height
   ======================================================================== */

/* PROG-BEGIN id=57 name=replace_lval_in_expr */
/* IN x -8 8 */
/* OBS c int */
/* OBS diff int */
static void prog_57(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    int32_t c = a + 1;
    a = 0;
    int32_t d = b + 1;
    int32_t diff = c - d;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, c);
    OBSERVE(1, diff);
}
/* PROG-END id=57 */
static void call_57(const arg_t *v) { prog_57((int32_t)v[0].i); }
static const prog_desc_t desc_57 = {
    57, "replace_lval_in_expr", call_57,
    1, {PS("x", -8LL, 8LL)},
    2, {{"c", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=58 name=replace_chain_two_kills */
/* IN x -8 8 */
/* OBS c int */
/* OBS diff int */
static void prog_58(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    int32_t k = b;
    int32_t c = a + 2;
    a = 100;
    b = 200;
    int32_t d = k + 2;
    int32_t diff = c - d;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, c);
    OBSERVE(1, diff);
}
/* PROG-END id=58 */
static void call_58(const arg_t *v) { prog_58((int32_t)v[0].i); }
static const prog_desc_t desc_58 = {
    58, "replace_chain_two_kills", call_58,
    1, {PS("x", -8LL, 8LL)},
    2, {{"c", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=59 name=replace_then_kill_heir */
/* IN x -8 8 */
/* OBS c int */
/* OBS d int */
static void prog_59(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    int32_t c = a + 1;
    a = 0;
    b = 50;
    int32_t d = b + 1;
    SNAP(1, c);
    /* EPILOGUE */
    OBSERVE(0, c);
    OBSERVE(1, d);
}
/* PROG-END id=59 */
static void call_59(const arg_t *v) { prog_59((int32_t)v[0].i); }
static const prog_desc_t desc_59 = {
    59, "replace_then_kill_heir", call_59,
    1, {PS("x", -8LL, 8LL)},
    2, {{"c", K_INT, 0}, {"d", K_INT, 0}}
};

/* PROG-BEGIN id=60 name=replace_expr_height_deep */
/* IN x -5 5 */
/* OBS r int */
/* OBS diff int */
static void prog_60(int32_t x)
{
    int32_t e0 = x + 1;
    int32_t e1 = e0 + 1;
    int32_t e2 = e1 + 1;
    int32_t e3 = e2 + 1;
    int32_t e4 = e3 + 1;
    int32_t e5 = e4 + 1;
    e0 = 0;
    e1 = 0;
    e2 = 0;
    e3 = 0;
    e4 = 0;
    int32_t r = e5;
    int32_t diff = r - (x + 6);
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, diff);
}
/* PROG-END id=60 */
static void call_60(const arg_t *v) { prog_60((int32_t)v[0].i); }
static const prog_desc_t desc_60 = {
    60, "replace_expr_height_deep", call_60,
    1, {PS("x", -5LL, 5LL)},
    2, {{"r", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=61 name=replace_readd_killed_expr */
/* IN x -6 6 */
/* OBS c1 int */
/* OBS c2 int */
/* OBS t int */
static void prog_61(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    int32_t c1 = a + 1;
    a = 10;
    int32_t c2 = a + 1;
    int32_t t = b + 1;
    SNAP(1, t);
    /* EPILOGUE */
    OBSERVE(0, c1);
    OBSERVE(1, c2);
    OBSERVE(2, t);
}
/* PROG-END id=61 */
static void call_61(const arg_t *v) { prog_61((int32_t)v[0].i); }
static const prog_desc_t desc_61 = {
    61, "replace_readd_killed_expr", call_61,
    1, {PS("x", -6LL, 6LL)},
    3, {{"c1", K_INT, 0}, {"c2", K_INT, 0}, {"t", K_INT, 0}}
};

/* PROG-BEGIN id=62 name=replace_simultaneous_ptr_kill */
/* IN x -5 5 */
/* IN c 0 1 */
/* OBS z int */
/* OBS w int */
static void prog_62(int32_t x, int32_t c)
{
    int32_t a = x;
    int32_t b = a;
    int32_t z = a + 1;
    int32_t *p = (c != 0) ? &a : &b;
    *p = 33;
    int32_t w = b + 1;
    SNAP(1, z);
    /* EPILOGUE */
    OBSERVE(0, z);
    OBSERVE(1, w);
}
/* PROG-END id=62 */
static void call_62(const arg_t *v) { prog_62((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_62 = {
    62, "replace_simultaneous_ptr_kill", call_62,
    2, {PS("x", -5LL, 5LL), PS("c", 0LL, 1LL)},
    2, {{"z", K_INT, 0}, {"w", K_INT, 0}}
};

/* PROG-BEGIN id=63 name=replace_with_deref_heir */
/* IN x -6 6 */
/* OBS c int */
/* OBS a int */
static void prog_63(int32_t x)
{
    int32_t a = x;
    int32_t *p = &a;
    int32_t t = *p;
    int32_t c = t + 3;
    t = 0;
    a = 88;
    SNAP(1, c);
    /* EPILOGUE */
    OBSERVE(0, c);
    OBSERVE(1, a);
}
/* PROG-END id=63 */
static void call_63(const arg_t *v) { prog_63((int32_t)v[0].i); }
static const prog_desc_t desc_63 = {
    63, "replace_with_deref_heir", call_63,
    1, {PS("x", -6LL, 6LL)},
    2, {{"c", K_INT, 0}, {"a", K_INT, 0}}
};

/* PROG-BEGIN id=64 name=replace_unify_existing_class */
/* IN x -6 6 */
/* OBS c int */
/* OBS d int */
/* OBS diff int */
static void prog_64(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    int32_t c = a + 4;
    int32_t d = b + 4;
    a = 99;
    int32_t diff = c - d;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, c);
    OBSERVE(1, d);
    OBSERVE(2, diff);
}
/* PROG-END id=64 */
static void call_64(const arg_t *v) { prog_64((int32_t)v[0].i); }
static const prog_desc_t desc_64 = {
    64, "replace_unify_existing_class", call_64,
    1, {PS("x", -6LL, 6LL)},
    3, {{"c", K_INT, 0}, {"d", K_INT, 0}, {"diff", K_INT, 0}}
};

/* ========================================================================
   Group I (65-72): Loops and join/widen
   ======================================================================== */

/* PROG-BEGIN id=65 name=loop_invariant_eq */
/* IN n 0 8 */
/* IN x -5 5 */
/* OBS diff int */
/* OBS acc int */
static void prog_65(int32_t n, int32_t x)
{
    int32_t y = x;
    int32_t acc = 0;
    int32_t i = 0;
    while (i < n) {
        acc = acc + (x - y) + 1;
        SNAP(1, acc);
        i = i + 1;
    }
    int32_t diff = x - y;
    /* EPILOGUE */
    OBSERVE(0, diff);
    OBSERVE(1, acc);
}
/* PROG-END id=65 */
static void call_65(const arg_t *v) { prog_65((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_65 = {
    65, "loop_invariant_eq", call_65,
    2, {PS("n", 0LL, 8LL), PS("x", -5LL, 5LL)},
    2, {{"diff", K_INT, 0}, {"acc", K_INT, 0}}
};

/* PROG-BEGIN id=66 name=loop_broken_eq */
/* IN n 0 8 */
/* IN x -5 5 */
/* OBS y int */
/* OBS diff int */
static void prog_66(int32_t n, int32_t x)
{
    int32_t y = x;
    int32_t i = 0;
    while (i < n) {
        y = y + 1;
        SNAP(1, y);
        i = i + 1;
    }
    int32_t diff = y - x;
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, diff);
}
/* PROG-END id=66 */
static void call_66(const arg_t *v) { prog_66((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_66 = {
    66, "loop_broken_eq", call_66,
    2, {PS("n", 0LL, 8LL), PS("x", -5LL, 5LL)},
    2, {{"y", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=67 name=loop_reestablished_eq */
/* IN n 0 8 */
/* OBS a int */
/* OBS b int */
static void prog_67(int32_t n)
{
    int32_t a = 0;
    int32_t b = 0;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        a = a + 2;
        b = a;
        SNAP(1, b);
    }
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=67 */
static void call_67(const arg_t *v) { prog_67((int32_t)v[0].i); }
static const prog_desc_t desc_67 = {
    67, "loop_reestablished_eq", call_67,
    1, {PS("n", 0LL, 8LL)},
    2, {{"a", K_INT, 0}, {"b", K_INT, 0}}
};

/* PROG-BEGIN id=68 name=loop_do_while_eq */
/* IN n 1 6 */
/* IN x -4 4 */
/* OBS a int */
/* OBS b int */
static void prog_68(int32_t n, int32_t x)
{
    int32_t a = x;
    int32_t b = 0;
    int32_t i = 0;
    do {
        b = a;
        SNAP(1, b);
        i = i + 1;
    } while (i < n);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=68 */
static void call_68(const arg_t *v) { prog_68((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_68 = {
    68, "loop_do_while_eq", call_68,
    2, {PS("n", 1LL, 6LL), PS("x", -4LL, 4LL)},
    2, {{"a", K_INT, 0}, {"b", K_INT, 0}}
};

/* PROG-BEGIN id=69 name=loop_nested_eq */
/* IN m 0 4 */
/* IN n 0 4 */
/* OBS s int */
/* OBS t int */
static void prog_69(int32_t m, int32_t n)
{
    int32_t s = 0;
    int32_t t = 0;
    int32_t i = 0;
    while (i < m) {
        int32_t j = 0;
        while (j < n) {
            s = s + 1;
            t = s;
            j = j + 1;
        }
        SNAP(1, t);
        i = i + 1;
    }
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, t);
}
/* PROG-END id=69 */
static void call_69(const arg_t *v) { prog_69((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_69 = {
    69, "loop_nested_eq", call_69,
    2, {PS("m", 0LL, 4LL), PS("n", 0LL, 4LL)},
    2, {{"s", K_INT, 0}, {"t", K_INT, 0}}
};

/* PROG-BEGIN id=70 name=loop_break_continue */
/* IN n 0 8 */
/* OBS i int */
/* OBS last int */
static void prog_70(int32_t n)
{
    int32_t i = 0;
    int32_t last = -1;
    while (i < n) {
        if (i == 5) {
            break;
        }
        if ((i & 1) != 0) {
            i = i + 1;
            continue;
        }
        last = i;
        SNAP(1, last);
        i = i + 1;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, last);
}
/* PROG-END id=70 */
static void call_70(const arg_t *v) { prog_70((int32_t)v[0].i); }
static const prog_desc_t desc_70 = {
    70, "loop_break_continue", call_70,
    1, {PS("n", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"last", K_INT, 0}}
};

/* PROG-BEGIN id=71 name=loop_array_ptr_step */
/* IN n 0 4 */
/* OBS p ofs a */
/* OBS sum int */
static void prog_71(int32_t n)
{
    int32_t a[4] = {2, 4, 6, 8};
    int32_t *p = a;
    int32_t sum = 0;
    int32_t i = 0;
    while (i < n) {
        int32_t v = *p;
        sum = sum + v;
        p = p + 1;
        i = i + 1;
    }
    SNAP(1, sum);
    /* EPILOGUE */
    OBSERVE(0, p);
    OBSERVE_BASE(0, a);
    OBSERVE(1, sum);
}
/* PROG-END id=71 */
static void call_71(const arg_t *v) { prog_71((int32_t)v[0].i); }
static const prog_desc_t desc_71 = {
    71, "loop_array_ptr_step", call_71,
    1, {PS("n", 0LL, 4LL)},
    2, {{"p", K_OFS, "a"}, {"sum", K_INT, 0}}
};

/* PROG-BEGIN id=72 name=loop_addr_index_bug_in_loop */
/* IN n 1 3 */
/* OBS eq int */
/* OBS vp int */
static void prog_72(int32_t n)
{
    int32_t a[4] = {10, 20, 30, 40};
    int32_t i = 0;
    int32_t *p = &a[i];
    while (i < n) {
        i = i + 1;
    }
    int32_t *q = &a[i];
    int32_t eq = (p == q) ? 1 : 0;
    int32_t vp = *p;
    SNAP(1, eq);
    /* EPILOGUE */
    OBSERVE(0, eq);
    OBSERVE(1, vp);
}
/* PROG-END id=72 */
static void call_72(const arg_t *v) { prog_72((int32_t)v[0].i); }
static const prog_desc_t desc_72 = {
    72, "loop_addr_index_bug_in_loop", call_72,
    1, {PS("n", 1LL, 3LL)},
    2, {{"eq", K_INT, 0}, {"vp", K_INT, 0}}
};

/* ========================================================================
   Group J (73-84): Function calls and recursion
   ======================================================================== */

/* PROG-BEGIN id=73 name=call_pure_id */
/* IN x -10 10 */
/* OBS r int */
/* OBS diff int */
static void prog_73(int32_t x)
{
    int32_t y = x;
    int32_t r = helper_id(y);
    int32_t diff = r - x;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, diff);
}
/* PROG-END id=73 */
static void call_73(const arg_t *v) { prog_73((int32_t)v[0].i); }
static const prog_desc_t desc_73 = {
    73, "call_pure_id", call_73,
    1, {PS("x", -10LL, 10LL)},
    2, {{"r", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=74 name=call_pure_add */
/* IN x -5 5 */
/* IN y -5 5 */
/* OBS r int */
/* OBS diff int */
static void prog_74(int32_t x, int32_t y)
{
    int32_t a = x;
    int32_t b = y;
    int32_t r = helper_add(a, b);
    int32_t diff = r - (x + y);
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, diff);
}
/* PROG-END id=74 */
static void call_74(const arg_t *v) { prog_74((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_74 = {
    74, "call_pure_add", call_74,
    2, {PS("x", -5LL, 5LL), PS("y", -5LL, 5LL)},
    2, {{"r", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=75 name=call_ptr_bump_kills */
/* IN x -8 8 */
/* OBS a int */
/* OBS b int */
/* OBS diff int */
static void prog_75(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    helper_bump_ptr(&a);
    int32_t diff = a - b;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
    OBSERVE(2, diff);
}
/* PROG-END id=75 */
static void call_75(const arg_t *v) { prog_75((int32_t)v[0].i); }
static const prog_desc_t desc_75 = {
    75, "call_ptr_bump_kills", call_75,
    1, {PS("x", -8LL, 8LL)},
    3, {{"a", K_INT, 0}, {"b", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=76 name=call_ptr_write_imprecise */
/* IN x -5 5 */
/* IN c 0 1 */
/* OBS a int */
/* OBS b int */
/* OBS y int */
static void prog_76(int32_t x, int32_t c)
{
    int32_t a = x;
    int32_t b = x;
    int32_t y = a;
    int32_t *p = (c != 0) ? &a : &b;
    helper_write_ptr(p, 42);
    SNAP(1, a);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
    OBSERVE(2, y);
}
/* PROG-END id=76 */
static void call_76(const arg_t *v) { prog_76((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_76 = {
    76, "call_ptr_write_imprecise", call_76,
    2, {PS("x", -5LL, 5LL), PS("c", 0LL, 1LL)},
    3, {{"a", K_INT, 0}, {"b", K_INT, 0}, {"y", K_INT, 0}}
};

/* PROG-BEGIN id=77 name=call_global_bump_kills */
/* IN x -8 8 */
/* OBS g int */
/* OBS y int */
/* OBS diff int */
static void prog_77(int32_t x)
{
    g_shared = x;
    int32_t y = g_shared;
    helper_bump_global(3);
    int32_t g = g_shared;
    int32_t diff = g - y;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, g);
    OBSERVE(1, y);
    OBSERVE(2, diff);
}
/* PROG-END id=77 */
static void call_77(const arg_t *v) { prog_77((int32_t)v[0].i); }
static const prog_desc_t desc_77 = {
    77, "call_global_bump_kills", call_77,
    1, {PS("x", -8LL, 8LL)},
    3, {{"g", K_INT, 0}, {"y", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=78 name=call_preserves_unrelated */
/* IN x -8 8 */
/* OBS a int */
/* OBS diff int */
static void prog_78(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    int32_t other = 1;
    helper_bump_ptr(&other);
    int32_t diff = a - b;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, diff);
}
/* PROG-END id=78 */
static void call_78(const arg_t *v) { prog_78((int32_t)v[0].i); }
static const prog_desc_t desc_78 = {
    78, "call_preserves_unrelated", call_78,
    1, {PS("x", -8LL, 8LL)},
    2, {{"a", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=79 name=call_seq_two_bumps */
/* IN x -8 8 */
/* OBS a int */
/* OBS diff int */
static void prog_79(int32_t x)
{
    int32_t a = x;
    int32_t b = a;
    helper_bump_ptr(&a);
    helper_bump_ptr(&b);
    int32_t diff = a - b;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, diff);
}
/* PROG-END id=79 */
static void call_79(const arg_t *v) { prog_79((int32_t)v[0].i); }
static const prog_desc_t desc_79 = {
    79, "call_seq_two_bumps", call_79,
    1, {PS("x", -8LL, 8LL)},
    2, {{"a", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=80 name=call_in_loop */
/* IN n 0 5 */
/* IN x -4 4 */
/* OBS a int */
/* OBS b int */
static void prog_80(int32_t n, int32_t x)
{
    int32_t a = x;
    int32_t b = x;
    int32_t i = 0;
    while (i < n) {
        helper_bump_ptr(&a);
        SNAP(1, a);
        i = i + 1;
    }
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
}
/* PROG-END id=80 */
static void call_80(const arg_t *v) { prog_80((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_80 = {
    80, "call_in_loop", call_80,
    2, {PS("n", 0LL, 5LL), PS("x", -4LL, 4LL)},
    2, {{"a", K_INT, 0}, {"b", K_INT, 0}}
};

/* PROG-BEGIN id=81 name=call_rec_pure_sum */
/* IN x -5 5 */
/* OBS r int */
/* OBS diff int */
static void prog_81(int32_t x)
{
    int32_t r = helper_rec_sum(2, x);
    int32_t diff = r - 3 * x;
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, diff);
}
/* PROG-END id=81 */
static void call_81(const arg_t *v) { prog_81((int32_t)v[0].i); }
static const prog_desc_t desc_81 = {
    81, "call_rec_pure_sum", call_81,
    1, {PS("x", -5LL, 5LL)},
    2, {{"r", K_INT, 0}, {"diff", K_INT, 0}}
};

/* PROG-BEGIN id=82 name=call_rec_mut_caller_local */
/* IN x 1 5 */
/* OBS diff int */
static void prog_82(int32_t x)
{
    int32_t dummy = 0;
    int32_t diff = helper_rec_mut(1, x, &dummy);
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, diff);
}
/* PROG-END id=82 */
static void call_82(const arg_t *v) { prog_82((int32_t)v[0].i); }
static const prog_desc_t desc_82 = {
    82, "call_rec_mut_caller_local", call_82,
    1, {PS("x", 1LL, 5LL)},
    1, {{"diff", K_INT, 0}}
};

/* PROG-BEGIN id=83 name=call_mutual_rec_mut_local */
/* IN x 1 5 */
/* OBS diff int */
static void prog_83(int32_t x)
{
    int32_t dummy = 0;
    int32_t diff = helper_mut_a(1, x, &dummy);
    SNAP(1, diff);
    /* EPILOGUE */
    OBSERVE(0, diff);
}
/* PROG-END id=83 */
static void call_83(const arg_t *v) { prog_83((int32_t)v[0].i); }
static const prog_desc_t desc_83 = {
    83, "call_mutual_rec_mut_local", call_83,
    1, {PS("x", 1LL, 5LL)},
    1, {{"diff", K_INT, 0}}
};

/* PROG-BEGIN id=84 name=call_global_and_local_eq */
/* IN x -6 6 */
/* OBS a int */
/* OBS g int */
static void prog_84(int32_t x)
{
    g_shared = x;
    int32_t a = helper_id(g_shared);
    helper_bump_global(5);
    int32_t g = g_shared;
    SNAP(1, g);
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, g);
}
/* PROG-END id=84 */
static void call_84(const arg_t *v) { prog_84((int32_t)v[0].i); }
static const prog_desc_t desc_84 = {
    84, "call_global_and_local_eq", call_84,
    1, {PS("x", -6LL, 6LL)},
    2, {{"a", K_INT, 0}, {"g", K_INT, 0}}
};

/* ========================================================================
   Driver
   ======================================================================== */

#include <stdio.h>
#include <string.h>

static const prog_desc_t *const all_progs[] = {
    &desc_1,  &desc_2,  &desc_3,  &desc_4,  &desc_5,  &desc_6,  &desc_7,  &desc_8,
    &desc_9,  &desc_10, &desc_11, &desc_12, &desc_13, &desc_14, &desc_15, &desc_16,
    &desc_17, &desc_18, &desc_19, &desc_20, &desc_21, &desc_22, &desc_23, &desc_24,
    &desc_25, &desc_26, &desc_27, &desc_28, &desc_29, &desc_30, &desc_31, &desc_32,
    &desc_33, &desc_34, &desc_35, &desc_36, &desc_37, &desc_38, &desc_39, &desc_40,
    &desc_41, &desc_42, &desc_43, &desc_44, &desc_45, &desc_46, &desc_47, &desc_48,
    &desc_49, &desc_50, &desc_51, &desc_52, &desc_53, &desc_54, &desc_55, &desc_56,
    &desc_57, &desc_58, &desc_59, &desc_60, &desc_61, &desc_62, &desc_63, &desc_64,
    &desc_65, &desc_66, &desc_67, &desc_68, &desc_69, &desc_70, &desc_71, &desc_72,
    &desc_73, &desc_74, &desc_75, &desc_76, &desc_77, &desc_78, &desc_79, &desc_80,
    &desc_81, &desc_82, &desc_83, &desc_84
};

#define CAND_CAP 320
#define TUPLE_CAP 400UL
#define RANDOM_TUPLES 64

static unsigned long long lcg_state = 1ULL;
static arg_t cand[MAXP][CAND_CAP];
static int ncand[MAXP];
static int hi_index[MAXP];
static unsigned long g_records = 0UL;
static int g_fail = 0;

static unsigned long long lcg32(void)
{
    lcg_state = lcg_state * 6364136223846793005ULL + 1442695040888963407ULL;
    return lcg_state >> 32;
}

static unsigned long long lcg64(void)
{
    unsigned long long hi = lcg32();
    unsigned long long lo = lcg32();
    return (hi << 32) | lo;
}

static void add_cand(int k, unsigned long long raw)
{
    int i;
    for (i = 0; i < ncand[k]; i++) {
        if (cand[k][i].u == raw) {
            return;
        }
    }
    if (ncand[k] < CAND_CAP) {
        cand[k][ncand[k]].u = raw;
        cand[k][ncand[k]].i = (long long)raw;
        ncand[k]++;
    }
}

static unsigned long long pick_value(unsigned long long lo, unsigned long long span, int mode)
{
    unsigned long long r = lcg64();
    if (span == ~0ULL) {
        return r;
    }
    if (mode == 0) {
        return lo + (r % (span + 1ULL));
    } else if (mode == 1) {
        unsigned long long d = r & 31ULL;
        return lo + (d % (span + 1ULL));
    } else {
        unsigned long long bit = 1ULL << (r & 63ULL);
        return lo + (bit % (span + 1ULL));
    }
}

static void build_cands(const param_desc_t *p, int k, unsigned long long exhaustive, int nsamples)
{
    unsigned long long lo = p->lo;
    unsigned long long span = p->hi - p->lo;
    unsigned long long v;
    int s;
    ncand[k] = 0;
    if (span < exhaustive) {
        for (v = 0ULL; v <= span; v++) {
            add_cand(k, lo + v);
        }
        hi_index[k] = ncand[k] - 1;
    } else {
        add_cand(k, lo);
        add_cand(k, lo + 1ULL);
        add_cand(k, p->hi - 1ULL);
        add_cand(k, p->hi);
        hi_index[k] = ncand[k] - 1;
        if (~0ULL - lo <= span) {
            add_cand(k, ~0ULL);
        }
        if (0ULL - lo <= span) {
            add_cand(k, 0ULL);
        }
        if (1ULL - lo <= span) {
            add_cand(k, 1ULL);
        }
        for (s = 0; s < nsamples; s++) {
            add_cand(k, pick_value(lo, span, s % 3));
        }
    }
}

static void print_inputs(const prog_desc_t *pd, const arg_t *args)
{
    int j;
    for (j = 0; j < pd->nparams; j++) {
        if (pd->params[j].kind == P_U) {
            printf(" %llu", args[j].u);
        } else {
            printf(" %lld", args[j].i);
        }
    }
    printf(" |");
}

static unsigned long long cook(const prog_desc_t *pd, int j, unsigned long long raw)
{
    int kind = pd->obs[j].kind;
    unsigned long long b = raw;
    int ok = 1;
    if (kind == K_OFS) {
        b = raw - g_obs_base[j];
        if (b > g_obs_size[j]) {
            ok = 0;
        }
    } else if (kind == K_INT && b + 0x80000000ULL > 0xFFFFFFFFULL) {
        ok = 0;
    } else if (kind == K_UINT && b > 0xFFFFFFFFULL) {
        ok = 0;
    }
    if (!ok) {
        fprintf(stderr, "FAIL: program %d slot %d (%s) does not fit its declared kind\n",
                pd->id, j, pd->obs[j].name);
        g_fail = 1;
    }
    return b;
}

static void run_one(const prog_desc_t *pd, const arg_t *args)
{
    int j;
    int s;
    for (j = 0; j < MAXO; j++) {
        g_obs_tag[j] = 0;
        g_obs_val[j] = 0ULL;
        g_obs_base[j] = 0ULL;
        g_obs_size[j] = 0ULL;
    }
    g_snap_n = 0;
    pd->call(args);
    if (g_snap_overflow != 0) {
        fprintf(stderr, "FAIL: program %d overflowed the snapshot buffer\n", pd->id);
        g_fail = 1;
        g_snap_overflow = 0;
    }
    for (j = 0; j < MAXO; j++) {
        int want = 0;
        if (j < pd->nobs) {
            want = (pd->obs[j].kind == K_OFS) ? 3 : 1;
        }
        if (g_obs_tag[j] != want) {
            fprintf(stderr, "FAIL: program %d slot %d was not stored as declared\n", pd->id, j);
            g_fail = 1;
        }
    }
    for (s = 0; s < g_snap_n; s++) {
        int slot = -1;
        for (j = 0; j < pd->nobs; j++) {
            if (strcmp(pd->obs[j].name, g_snap_name[s]) == 0) {
                slot = j;
            }
        }
        if (slot < 0) {
            fprintf(stderr, "FAIL: program %d snapshots %s, which is not observed\n",
                    pd->id, g_snap_name[s]);
            g_fail = 1;
            continue;
        }
        printf("S %d %d", pd->id, g_snap_point[s]);
        print_inputs(pd, args);
        printf(" %s=%016llx\n", pd->obs[slot].name, cook(pd, slot, g_snap_val[s]));
        g_records++;
    }
    printf("R %d", pd->id);
    print_inputs(pd, args);
    for (j = 0; j < pd->nobs; j++) {
        printf(" %s=%016llx", pd->obs[j].name, cook(pd, j, g_obs_val[j]));
    }
    printf("\n");
    g_records++;
}

static void run_prog(const prog_desc_t *pd)
{
    int np = pd->nparams;
    unsigned long long exhaustive;
    int nsamples;
    unsigned long product = 1UL;
    unsigned long full = 1UL;
    int idx[MAXP];
    arg_t args[MAXP];
    int k;
    if (np < 1 || np > MAXP || pd->nobs < 1 || pd->nobs > MAXO) {
        fprintf(stderr, "FAIL: program %d has a bad table row\n", pd->id);
        g_fail = 1;
        return;
    }
    lcg_state = 0x9e3779b97f4a7c15ULL ^ ((unsigned long long)pd->id * 0x100000001b3ULL);
    for (k = 0; k < np; k++) {
        unsigned long long span = pd->params[k].hi - pd->params[k].lo;
        if (span >= 256ULL || full > TUPLE_CAP) {
            full = TUPLE_CAP + 1UL;
        } else {
            full *= (unsigned long)span + 1UL;
        }
    }
    if (np == 1 || full <= TUPLE_CAP) {
        exhaustive = 256ULL;
        nsamples = 40;
    } else if (np == 2) {
        exhaustive = 12ULL;
        nsamples = 8;
    } else {
        exhaustive = 6ULL;
        nsamples = 4;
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
        }
        for (t = 0; t < RANDOM_TUPLES; t++) {
            for (k = 0; k < np; k++) {
                unsigned long long r = lcg32();
                args[k] = cand[k][r % (unsigned long long)ncand[k]];
            }
            run_one(pd, args);
        }
    }
}

int main(void)
{
    size_t k;
    for (k = 0; k < sizeof all_progs / sizeof all_progs[0]; k++) {
        if (all_progs[k]->id != (int)k + 1) {
            fprintf(stderr, "FAIL: program ids are not consecutive at index %lu\n", (unsigned long)k);
            g_fail = 1;
        }
        run_prog(all_progs[k]);
    }
    printf("TOTAL %lu\n", g_records);
    if (g_fail != 0) {
        return 2;
    }
    return 0;
}
