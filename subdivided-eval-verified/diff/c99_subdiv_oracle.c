/* Real C99 ground-truth oracle for SubdividedEval_core verification.

   Purpose
   -------
   This file holds 40 small, strictly UB-free C99 test programs exercising
   non-linear expressions and guard reductions for Eva's subdivision engine
   (-eva-subdivide-non-linear and reduce_by_enumeration), plus a driver that
   runs each program on concrete inputs from declared input ranges.

   Build contract: gcc and clang, -std=c99 -O2 / -O0 -Wall -Wextra -Werror,
   plus clang -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all;
   all binaries print byte-identical output.

   Program grammar
   ---------------
     / * PROG-BEGIN id=<n> name=<ident> * /
     / * GROUP <group> * /
     / * IN <param> <lo> <hi> * /
     / * SPECIALS <param> * /
     / * OBS <name> <kind> * /
     static void prog_<n>(...) { ... / * EPILOGUE * / OBSERVE(...); }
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
struct Pair {
    int x;
    int y;
};
/* TYPES-END */

/* =========================================================================
   Group 1: Integer non-linear expressions (ids 1..14)
   ========================================================================= */

/* PROG-BEGIN id=1 name=int_quad_peak */
/* GROUP integer_nonlinear */
/* IN x 0 10 */
/* OBS r int */
static void prog_1(int x)
{
    int r = x * (10 - x);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=1 */

/* PROG-BEGIN id=2 name=int_self_sub */
/* GROUP integer_nonlinear */
/* IN x -100 100 */
/* OBS r int */
/* OBS s int */
static void prog_2(int x)
{
    int r = x - x;
    int s = (x + 5) - (x + 2);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, s);
}
/* PROG-END id=2 */

/* PROG-BEGIN id=3 name=int_diff_sq */
/* GROUP integer_nonlinear */
/* IN x -20 20 */
/* IN y -20 20 */
/* OBS r int */
/* OBS d int */
static void prog_3(int x, int y)
{
    int r = (x + y) * (x - y);
    int d = (x * x - y * y) - r;
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, d);
}
/* PROG-END id=3 */

/* PROG-BEGIN id=4 name=int_poly_cubic */
/* GROUP integer_nonlinear */
/* IN x -5 5 */
/* OBS r int */
static void prog_4(int x)
{
    int r = x * x * x - 12 * x;
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=4 */

/* PROG-BEGIN id=5 name=int_unsigned_wrap */
/* GROUP integer_nonlinear */
/* IN x 0 200 */
/* OBS r uint */
/* OBS w uint */
static void prog_5(int x)
{
    unsigned int u = (unsigned int)x;
    unsigned int r = u * (100u - u);
    unsigned int w = u - u;
    /* EPILOGUE */
    OBSERVE_UINT(0, r);
    OBSERVE_UINT(1, w);
}
/* PROG-END id=5 */

/* PROG-BEGIN id=6 name=int_narrow_uchar */
/* GROUP integer_nonlinear */
/* IN x 0 255 */
/* OBS r int */
/* OBS c uint */
static void prog_6(int x)
{
    unsigned char c = (unsigned char)x;
    int r = (int)c * (255 - (int)c);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_UINT(1, c);
}
/* PROG-END id=6 */

/* PROG-BEGIN id=7 name=int_div_nonlin */
/* GROUP integer_nonlinear */
/* IN x -10 10 */
/* OBS q int */
/* OBS m int */
static void prog_7(int x)
{
    int q = (x * x) / (x + 11);
    int m = (x * x) % (x + 11);
    /* EPILOGUE */
    OBSERVE_INT(0, q);
    OBSERVE_INT(1, m);
}
/* PROG-END id=7 */

/* PROG-BEGIN id=8 name=int_div_self */
/* GROUP integer_nonlinear */
/* IN x 0 50 */
/* OBS r int */
/* OBS q int */
static void prog_8(int x)
{
    int r = (x + 1) / (x + 1);
    int q = (2 * x + 3) / (x + 2);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, q);
}
/* PROG-END id=8 */

/* PROG-BEGIN id=9 name=int_shift_nonlin */
/* GROUP integer_nonlinear */
/* IN x 0 255 */
/* IN k 0 7 */
/* OBS r int */
/* OBS s uint */
static void prog_9(int x, int k)
{
    int r = (x << 2) - (x << 1) - x;
    unsigned int s = ((unsigned int)x << k) >> k;
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_UINT(1, s);
}
/* PROG-END id=9 */

/* PROG-BEGIN id=10 name=int_bitmask_nonlin */
/* GROUP integer_nonlinear */
/* IN x 0 255 */
/* IN y 0 255 */
/* OBS r int */
/* OBS z int */
static void prog_10(int x, int y)
{
    int a = x & 15;
    int r = a * (15 - a);
    int z = (x & y) - (x & y);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, z);
}
/* PROG-END id=10 */

/* PROG-BEGIN id=11 name=int_64_nonlin */
/* GROUP integer_nonlinear */
/* IN x 0 1000000 */
/* OBS r long */
static void prog_11(int x)
{
    long long lx = (long long)x;
    long long r = lx * (1000000LL - lx);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=11 */

/* PROG-BEGIN id=12 name=int_three_vars */
/* GROUP integer_nonlinear */
/* IN x -5 5 */
/* IN y -5 5 */
/* IN z -5 5 */
/* OBS r int */
static void prog_12(int x, int y, int z)
{
    int r = (x - y) * (y - z) + (z - x) * (x - y);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=12 */

/* PROG-BEGIN id=13 name=int_four_vars */
/* GROUP integer_nonlinear */
/* IN a -3 3 */
/* IN b -3 3 */
/* IN c -3 3 */
/* IN d -3 3 */
/* OBS r int */
static void prog_13(int a, int b, int c, int d)
{
    int r = (a + b) * (c + d) - a * c - b * d;
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=13 */

/* PROG-BEGIN id=14 name=int_extremes_safe */
/* GROUP integer_nonlinear */
/* IN x -2147483647 2147483647 */
/* OBS r int */
static void prog_14(int x)
{
    int r = (x / 2) * 2 - x;
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=14 */

/* =========================================================================
   Group 2: IEEE-754 floating-point non-linear expressions (ids 15..24)
   ========================================================================= */

/* PROG-BEGIN id=15 name=flt_quad_unit */
/* GROUP float_nonlinear */
/* IN x 0 1 */
/* OBS r double */
static void prog_15(double x)
{
    double r = x * (1.0 - x);
    /* EPILOGUE */
    OBSERVE_FLT(0, r);
}
/* PROG-END id=15 */

/* PROG-BEGIN id=16 name=flt_self_sub_finite */
/* GROUP float_nonlinear */
/* IN x -10 10 */
/* OBS r double */
static void prog_16(double x)
{
    double r = x - x;
    /* EPILOGUE */
    OBSERVE_FLT(0, r);
}
/* PROG-END id=16 */

/* PROG-BEGIN id=17 name=flt_self_sub_specials */
/* GROUP float_nonlinear */
/* IN x -4 4 */
/* SPECIALS x */
/* OBS r double */
/* OBS p double */
static void prog_17(double x)
{
    double r = x - x;
    double p = x * (1.0 - x);
    /* EPILOGUE */
    OBSERVE_FLT(0, r);
    OBSERVE_FLT(1, p);
}
/* PROG-END id=17 */

/* PROG-BEGIN id=18 name=flt_signed_zero */
/* GROUP float_nonlinear */
/* IN x -2 2 */
/* SPECIALS x */
/* OBS z double */
/* OBS r double */
static void prog_18(double x)
{
    double z = x * 0.0;
    double r = (x - x) + x;
    /* EPILOGUE */
    OBSERVE_FLT(0, z);
    OBSERVE_FLT(1, r);
}
/* PROG-END id=18 */

/* PROG-BEGIN id=19 name=flt_div_nonlin */
/* GROUP float_nonlinear */
/* IN x -10 10 */
/* OBS r double */
static void prog_19(double x)
{
    double r = x / (x * x + 1.0);
    /* EPILOGUE */
    OBSERVE_FLT(0, r);
}
/* PROG-END id=19 */

/* PROG-BEGIN id=20 name=flt_div_specials */
/* GROUP float_nonlinear */
/* IN x -4 4 */
/* SPECIALS x */
/* OBS r double */
static void prog_20(double x)
{
    double r = 1.0 / (x * x + 1.0);
    /* EPILOGUE */
    OBSERVE_FLT(0, r);
}
/* PROG-END id=20 */

/* PROG-BEGIN id=21 name=flt_subnormal_nonlin */
/* GROUP float_nonlinear */
/* IN x -2 2 */
/* OBS r double */
/* OBS d double */
static void prog_21(double x)
{
    double s = x * 1.1125369292536007e-308;
    double r = s * (1.0 - s);
    double d = s - s;
    /* EPILOGUE */
    OBSERVE_FLT(0, r);
    OBSERVE_FLT(1, d);
}
/* PROG-END id=21 */

/* PROG-BEGIN id=22 name=flt_single_quad */
/* GROUP float_nonlinear */
/* IN x 0 4 */
/* SPECIALS x */
/* OBS r float */
/* OBS d float */
static void prog_22(float x)
{
    float r = x * (4.0f - x);
    float d = x - x;
    /* EPILOGUE */
    OBSERVE_FLT(0, r);
    OBSERVE_FLT(1, d);
}
/* PROG-END id=22 */

/* PROG-BEGIN id=23 name=flt_two_var_nonlin */
/* GROUP float_nonlinear */
/* IN x -5 5 */
/* IN y -5 5 */
/* OBS r double */
static void prog_23(double x, double y)
{
    double r = (x - y) * (x - y);
    /* EPILOGUE */
    OBSERVE_FLT(0, r);
}
/* PROG-END id=23 */

/* PROG-BEGIN id=24 name=flt_rounding_boundary */
/* GROUP float_nonlinear */
/* IN x 0 8 */
/* OBS r double */
static void prog_24(double x)
{
    double base = 9007199254740992.0;
    double v = base + x;
    double r = (v - base) - x;
    /* EPILOGUE */
    OBSERVE_FLT(0, r);
}
/* PROG-END id=24 */

/* =========================================================================
   Group 3: Multi-base pointer differences & arithmetic (ids 25..29)
   ========================================================================= */

/* PROG-BEGIN id=25 name=ptr_same_array_self_diff */
/* GROUP pointer_nonlinear */
/* IN i 0 15 */
/* OBS d long */
static void prog_25(int i)
{
    int a[16];
    int *p = &a[i];
    long long d = (long long)(p - p);
    /* EPILOGUE */
    OBSERVE_INT(0, d);
}
/* PROG-END id=25 */

/* PROG-BEGIN id=26 name=ptr_same_array_rel_diff */
/* GROUP pointer_nonlinear */
/* IN i 0 15 */
/* IN j 0 15 */
/* OBS d long */
/* OBS s long */
static void prog_26(int i, int j)
{
    int a[16];
    int *p = &a[i];
    int *q = &a[j];
    long long d = (long long)((p - q) + (q - p));
    long long s = (long long)(p - q);
    /* EPILOGUE */
    OBSERVE_INT(0, d);
    OBSERVE_INT(1, s);
}
/* PROG-END id=26 */

/* PROG-BEGIN id=27 name=ptr_offset_corr */
/* GROUP pointer_nonlinear */
/* IN i 0 20 */
/* OBS d long */
static void prog_27(int i)
{
    int a[32];
    int *p = &a[i];
    long long d = (long long)((p + 4) - p);
    /* EPILOGUE */
    OBSERVE_INT(0, d);
}
/* PROG-END id=27 */

/* PROG-BEGIN id=28 name=ptr_multibase_select */
/* GROUP pointer_nonlinear */
/* IN c 0 1 */
/* IN i 0 7 */
/* OBS r int */
static void prog_28(int c, int i)
{
    int a[8];
    int b[8];
    int k;
    int *p;
    int v;
    int r;
    for (k = 0; k < 8; k++) {
        a[k] = k;
        b[k] = 7 - k;
    }
    if (c == 0) {
        p = &a[i];
    } else {
        p = &b[i];
    }
    v = *p;
    r = v * (7 - v);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=28 */

/* PROG-BEGIN id=29 name=ptr_multibase_diff_same */
/* GROUP pointer_nonlinear */
/* IN c 0 1 */
/* IN i 0 6 */
/* OBS d long */
static void prog_29(int c, int i)
{
    int a[8];
    int b[8];
    int *p;
    long long d;
    if (c == 0) {
        p = &a[i];
    } else {
        p = &b[i];
    }
    d = (long long)((p + 1) - p);
    /* EPILOGUE */
    OBSERVE_INT(0, d);
}
/* PROG-END id=29 */

/* =========================================================================
   Group 4: Volatile and aliased lvalues (ids 30..34)
   ========================================================================= */

/* PROG-BEGIN id=30 name=alias_ptr_deref_sub */
/* GROUP volatile_aliased */
/* IN c 0 1 */
/* IN x 0 10 */
/* IN y 0 10 */
/* OBS r int */
/* OBS q int */
static void prog_30(int c, int x, int y)
{
    int a = x;
    int b = y;
    int *p;
    int r;
    int q;
    if (c == 0) {
        p = &a;
    } else {
        p = &b;
    }
    r = (*p) - (*p);
    q = (*p) * (10 - (*p));
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, q);
}
/* PROG-END id=30 */

/* PROG-BEGIN id=31 name=alias_array_elem_sub */
/* GROUP volatile_aliased */
/* IN i 0 7 */
/* OBS r int */
/* OBS q int */
static void prog_31(int i)
{
    int a[8];
    int k;
    int r;
    int q;
    for (k = 0; k < 8; k++) {
        a[k] = k;
    }
    r = a[i] - a[i];
    q = a[i] * (7 - a[i]);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, q);
}
/* PROG-END id=31 */

/* PROG-BEGIN id=32 name=alias_struct_fields */
/* GROUP volatile_aliased */
/* IN x -10 10 */
/* IN y -10 10 */
/* OBS r int */
static void prog_32(int x, int y)
{
    struct Pair s;
    int r;
    s.x = x;
    s.y = y;
    r = (s.x + s.y) * (s.x - s.y);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=32 */

/* PROG-BEGIN id=33 name=alias_two_ptrs_write */
/* GROUP volatile_aliased */
/* IN c 0 1 */
/* IN x 0 10 */
/* IN y 0 10 */
/* OBS r int */
static void prog_33(int c, int x, int y)
{
    int a = x;
    int b = y;
    int *p;
    int *q;
    int r;
    if (c == 0) {
        p = &a;
        q = &a;
    } else {
        p = &a;
        q = &b;
    }
    *p = *p + 1;
    r = (*q) - (*q);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=33 */

/* PROG-BEGIN id=34 name=volatile_local_sub */
/* GROUP volatile_aliased */
/* IN x 0 255 */
/* OBS r int */
/* OBS q int */
static void prog_34(int x)
{
    volatile unsigned char v = (unsigned char)x;
    int r = (int)v - (int)v;
    int q = (int)v * (255 - (int)v);
    /* EPILOGUE */
    OBSERVE_INT(0, r);
    OBSERVE_INT(1, q);
}
/* PROG-END id=34 */

/* =========================================================================
   Group 5: reduce_by_enumeration guard cases (ids 35..40)
   ========================================================================= */

/* PROG-BEGIN id=35 name=enum_quad_guard */
/* GROUP reduce_by_enum */
/* IN x 0 10 */
/* OBS r int */
static void prog_35(int x)
{
    int r = -1;
    if (x * (10 - x) >= 21) {
        r = x;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=35 */

/* PROG-BEGIN id=36 name=enum_eq_guard */
/* GROUP reduce_by_enum */
/* IN x -10 10 */
/* OBS r int */
static void prog_36(int x)
{
    int r = -100;
    if (x * x == 9) {
        r = x;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=36 */

/* PROG-BEGIN id=37 name=enum_two_var_guard */
/* GROUP reduce_by_enum */
/* IN x 0 10 */
/* IN y 0 10 */
/* OBS r int */
static void prog_37(int x, int y)
{
    int r = 0;
    if (x + y == 10 && x * y == 24) {
        r = x;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=37 */

/* PROG-BEGIN id=38 name=enum_float_guard */
/* GROUP reduce_by_enum */
/* IN x -5 5 */
/* SPECIALS x */
/* OBS r double */
static void prog_38(double x)
{
    double r = -10.0;
    if (x * x <= 4.0) {
        r = x;
    }
    /* EPILOGUE */
    OBSERVE_FLT(0, r);
}
/* PROG-END id=38 */

/* PROG-BEGIN id=39 name=enum_ptr_guard */
/* GROUP reduce_by_enum */
/* IN i 0 5 */
/* OBS r int */
static void prog_39(int i)
{
    int a[6];
    int *p = &a[i];
    int r = -1;
    if (p == &a[2] || p == &a[4]) {
        r = i;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=39 */

/* PROG-BEGIN id=40 name=enum_large_range_guard */
/* GROUP reduce_by_enum */
/* IN x 0 100 */
/* OBS r int */
static void prog_40(int x)
{
    int r = -1;
    if (x * x - 100 * x + 2400 == 0) {
        r = x;
    }
    /* EPILOGUE */
    OBSERVE_INT(0, r);
}
/* PROG-END id=40 */

/* =========================================================================
   Driver (not parsed by Eva harness)
   ========================================================================= */

#include <stdio.h>
#include <string.h>

enum { P_S = 1, P_U = 2, P_F = 3 };
enum { K_INT = 1, K_UINT = 2, K_LONG = 3, K_ULONG = 4, K_FLOAT = 5, K_DOUBLE = 6 };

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
    const char *name;
    int nparams;
    param_desc_t params[MAXP];
    int nobs;
    obs_desc_t obs[MAXO];
    void (*call)(const arg_t *args);
} prog_desc_t;

static unsigned long long bits_of_double(double d)
{
    unsigned long long b = 0ULL;
    memcpy(&b, &d, sizeof b);
    return b;
}

static double double_of_bits(unsigned long long b)
{
    double d = 0.0;
    memcpy(&d, &b, sizeof d);
    return d;
}

static void call_1(const arg_t *a) { prog_1((int)a[0].i); }
static void call_2(const arg_t *a) { prog_2((int)a[0].i); }
static void call_3(const arg_t *a) { prog_3((int)a[0].i, (int)a[1].i); }
static void call_4(const arg_t *a) { prog_4((int)a[0].i); }
static void call_5(const arg_t *a) { prog_5((int)a[0].i); }
static void call_6(const arg_t *a) { prog_6((int)a[0].i); }
static void call_7(const arg_t *a) { prog_7((int)a[0].i); }
static void call_8(const arg_t *a) { prog_8((int)a[0].i); }
static void call_9(const arg_t *a) { prog_9((int)a[0].i, (int)a[1].i); }
static void call_10(const arg_t *a) { prog_10((int)a[0].i, (int)a[1].i); }
static void call_11(const arg_t *a) { prog_11((int)a[0].i); }
static void call_12(const arg_t *a) { prog_12((int)a[0].i, (int)a[1].i, (int)a[2].i); }
static void call_13(const arg_t *a) { prog_13((int)a[0].i, (int)a[1].i, (int)a[2].i, (int)a[3].i); }
static void call_14(const arg_t *a) { prog_14((int)a[0].i); }
static void call_15(const arg_t *a) { prog_15(a[0].d); }
static void call_16(const arg_t *a) { prog_16(a[0].d); }
static void call_17(const arg_t *a) { prog_17(a[0].d); }
static void call_18(const arg_t *a) { prog_18(a[0].d); }
static void call_19(const arg_t *a) { prog_19(a[0].d); }
static void call_20(const arg_t *a) { prog_20(a[0].d); }
static void call_21(const arg_t *a) { prog_21(a[0].d); }
static void call_22(const arg_t *a) { prog_22((float)a[0].d); }
static void call_23(const arg_t *a) { prog_23(a[0].d, a[1].d); }
static void call_24(const arg_t *a) { prog_24(a[0].d); }
static void call_25(const arg_t *a) { prog_25((int)a[0].i); }
static void call_26(const arg_t *a) { prog_26((int)a[0].i, (int)a[1].i); }
static void call_27(const arg_t *a) { prog_27((int)a[0].i); }
static void call_28(const arg_t *a) { prog_28((int)a[0].i, (int)a[1].i); }
static void call_29(const arg_t *a) { prog_29((int)a[0].i, (int)a[1].i); }
static void call_30(const arg_t *a) { prog_30((int)a[0].i, (int)a[1].i, (int)a[2].i); }
static void call_31(const arg_t *a) { prog_31((int)a[0].i); }
static void call_32(const arg_t *a) { prog_32((int)a[0].i, (int)a[1].i); }
static void call_33(const arg_t *a) { prog_33((int)a[0].i, (int)a[1].i, (int)a[2].i); }
static void call_34(const arg_t *a) { prog_34((int)a[0].i); }
static void call_35(const arg_t *a) { prog_35((int)a[0].i); }
static void call_36(const arg_t *a) { prog_36((int)a[0].i); }
static void call_37(const arg_t *a) { prog_37((int)a[0].i, (int)a[1].i); }
static void call_38(const arg_t *a) { prog_38(a[0].d); }
static void call_39(const arg_t *a) { prog_39((int)a[0].i); }
static void call_40(const arg_t *a) { prog_40((int)a[0].i); }

static const prog_desc_t desc_1 = { 1, "int_quad_peak", 1, { { P_S, 0, 10, 0 } }, 1, { { "r", K_INT } }, call_1 };
static const prog_desc_t desc_2 = { 2, "int_self_sub", 1, { { P_S, -100, 100, 0 } }, 2, { { "r", K_INT }, { "s", K_INT } }, call_2 };
static const prog_desc_t desc_3 = { 3, "int_diff_sq", 2, { { P_S, -20, 20, 0 }, { P_S, -20, 20, 0 } }, 2, { { "r", K_INT }, { "d", K_INT } }, call_3 };
static const prog_desc_t desc_4 = { 4, "int_poly_cubic", 1, { { P_S, -5, 5, 0 } }, 1, { { "r", K_INT } }, call_4 };
static const prog_desc_t desc_5 = { 5, "int_unsigned_wrap", 1, { { P_S, 0, 200, 0 } }, 2, { { "r", K_UINT }, { "w", K_UINT } }, call_5 };
static const prog_desc_t desc_6 = { 6, "int_narrow_uchar", 1, { { P_S, 0, 255, 0 } }, 2, { { "r", K_INT }, { "c", K_UINT } }, call_6 };
static const prog_desc_t desc_7 = { 7, "int_div_nonlin", 1, { { P_S, -10, 10, 0 } }, 2, { { "q", K_INT }, { "m", K_INT } }, call_7 };
static const prog_desc_t desc_8 = { 8, "int_div_self", 1, { { P_S, 0, 50, 0 } }, 2, { { "r", K_INT }, { "q", K_INT } }, call_8 };
static const prog_desc_t desc_9 = { 9, "int_shift_nonlin", 2, { { P_S, 0, 255, 0 }, { P_S, 0, 7, 0 } }, 2, { { "r", K_INT }, { "s", K_UINT } }, call_9 };
static const prog_desc_t desc_10 = { 10, "int_bitmask_nonlin", 2, { { P_S, 0, 255, 0 }, { P_S, 0, 255, 0 } }, 2, { { "r", K_INT }, { "z", K_INT } }, call_10 };
static const prog_desc_t desc_11 = { 11, "int_64_nonlin", 1, { { P_S, 0, 1000000, 0 } }, 1, { { "r", K_LONG } }, call_11 };
static const prog_desc_t desc_12 = { 12, "int_three_vars", 3, { { P_S, -5, 5, 0 }, { P_S, -5, 5, 0 }, { P_S, -5, 5, 0 } }, 1, { { "r", K_INT } }, call_12 };
static const prog_desc_t desc_13 = { 13, "int_four_vars", 4, { { P_S, -3, 3, 0 }, { P_S, -3, 3, 0 }, { P_S, -3, 3, 0 }, { P_S, -3, 3, 0 } }, 1, { { "r", K_INT } }, call_13 };
static const prog_desc_t desc_14 = { 14, "int_extremes_safe", 1, { { P_S, -2147483647, 2147483647, 0 } }, 1, { { "r", K_INT } }, call_14 };
static const prog_desc_t desc_15 = { 15, "flt_quad_unit", 1, { { P_F, 0, 1, 0 } }, 1, { { "r", K_DOUBLE } }, call_15 };
static const prog_desc_t desc_16 = { 16, "flt_self_sub_finite", 1, { { P_F, -10, 10, 0 } }, 1, { { "r", K_DOUBLE } }, call_16 };
static const prog_desc_t desc_17 = { 17, "flt_self_sub_specials", 1, { { P_F, -4, 4, 1 } }, 2, { { "r", K_DOUBLE }, { "p", K_DOUBLE } }, call_17 };
static const prog_desc_t desc_18 = { 18, "flt_signed_zero", 1, { { P_F, -2, 2, 1 } }, 2, { { "z", K_DOUBLE }, { "r", K_DOUBLE } }, call_18 };
static const prog_desc_t desc_19 = { 19, "flt_div_nonlin", 1, { { P_F, -10, 10, 0 } }, 1, { { "r", K_DOUBLE } }, call_19 };
static const prog_desc_t desc_20 = { 20, "flt_div_specials", 1, { { P_F, -4, 4, 1 } }, 1, { { "r", K_DOUBLE } }, call_20 };
static const prog_desc_t desc_21 = { 21, "flt_subnormal_nonlin", 1, { { P_F, -2, 2, 0 } }, 2, { { "r", K_DOUBLE }, { "d", K_DOUBLE } }, call_21 };
static const prog_desc_t desc_22 = { 22, "flt_single_quad", 1, { { P_F, 0, 4, 1 } }, 2, { { "r", K_FLOAT }, { "d", K_FLOAT } }, call_22 };
static const prog_desc_t desc_23 = { 23, "flt_two_var_nonlin", 2, { { P_F, -5, 5, 0 }, { P_F, -5, 5, 0 } }, 1, { { "r", K_DOUBLE } }, call_23 };
static const prog_desc_t desc_24 = { 24, "flt_rounding_boundary", 1, { { P_F, 0, 8, 0 } }, 1, { { "r", K_DOUBLE } }, call_24 };
static const prog_desc_t desc_25 = { 25, "ptr_same_array_self_diff", 1, { { P_S, 0, 15, 0 } }, 1, { { "d", K_LONG } }, call_25 };
static const prog_desc_t desc_26 = { 26, "ptr_same_array_rel_diff", 2, { { P_S, 0, 15, 0 }, { P_S, 0, 15, 0 } }, 2, { { "d", K_LONG }, { "s", K_LONG } }, call_26 };
static const prog_desc_t desc_27 = { 27, "ptr_offset_corr", 1, { { P_S, 0, 20, 0 } }, 1, { { "d", K_LONG } }, call_27 };
static const prog_desc_t desc_28 = { 28, "ptr_multibase_select", 2, { { P_S, 0, 1, 0 }, { P_S, 0, 7, 0 } }, 1, { { "r", K_INT } }, call_28 };
static const prog_desc_t desc_29 = { 29, "ptr_multibase_diff_same", 2, { { P_S, 0, 1, 0 }, { P_S, 0, 6, 0 } }, 1, { { "d", K_LONG } }, call_29 };
static const prog_desc_t desc_30 = { 30, "alias_ptr_deref_sub", 3, { { P_S, 0, 1, 0 }, { P_S, 0, 10, 0 }, { P_S, 0, 10, 0 } }, 2, { { "r", K_INT }, { "q", K_INT } }, call_30 };
static const prog_desc_t desc_31 = { 31, "alias_array_elem_sub", 1, { { P_S, 0, 7, 0 } }, 2, { { "r", K_INT }, { "q", K_INT } }, call_31 };
static const prog_desc_t desc_32 = { 32, "alias_struct_fields", 2, { { P_S, -10, 10, 0 }, { P_S, -10, 10, 0 } }, 1, { { "r", K_INT } }, call_32 };
static const prog_desc_t desc_33 = { 33, "alias_two_ptrs_write", 3, { { P_S, 0, 1, 0 }, { P_S, 0, 10, 0 }, { P_S, 0, 10, 0 } }, 1, { { "r", K_INT } }, call_33 };
static const prog_desc_t desc_34 = { 34, "volatile_local_sub", 1, { { P_S, 0, 255, 0 } }, 2, { { "r", K_INT }, { "q", K_INT } }, call_34 };
static const prog_desc_t desc_35 = { 35, "enum_quad_guard", 1, { { P_S, 0, 10, 0 } }, 1, { { "r", K_INT } }, call_35 };
static const prog_desc_t desc_36 = { 36, "enum_eq_guard", 1, { { P_S, -10, 10, 0 } }, 1, { { "r", K_INT } }, call_36 };
static const prog_desc_t desc_37 = { 37, "enum_two_var_guard", 2, { { P_S, 0, 10, 0 }, { P_S, 0, 10, 0 } }, 1, { { "r", K_INT } }, call_37 };
static const prog_desc_t desc_38 = { 38, "enum_float_guard", 1, { { P_F, -5, 5, 1 } }, 1, { { "r", K_DOUBLE } }, call_38 };
static const prog_desc_t desc_39 = { 39, "enum_ptr_guard", 1, { { P_S, 0, 5, 0 } }, 1, { { "r", K_INT } }, call_39 };
static const prog_desc_t desc_40 = { 40, "enum_large_range_guard", 1, { { P_S, 0, 100, 0 } }, 1, { { "r", K_INT } }, call_40 };

static const prog_desc_t *const all_progs[] = {
    &desc_1, &desc_2, &desc_3, &desc_4, &desc_5, &desc_6, &desc_7, &desc_8,
    &desc_9, &desc_10, &desc_11, &desc_12, &desc_13, &desc_14, &desc_15, &desc_16,
    &desc_17, &desc_18, &desc_19, &desc_20, &desc_21, &desc_22, &desc_23, &desc_24,
    &desc_25, &desc_26, &desc_27, &desc_28, &desc_29, &desc_30, &desc_31, &desc_32,
    &desc_33, &desc_34, &desc_35, &desc_36, &desc_37, &desc_38, &desc_39, &desc_40
};

#define MAXC 300
#define TUPLE_CAP 400UL
#define RANDOM_TUPLES 200

static arg_t cand[MAXP][MAXC];
static int ncand[MAXP];
static int hi_index[MAXP];
static unsigned long long lcg_state;
static int g_fail = 0;

static unsigned long long lcg32(void)
{
    lcg_state = lcg_state * 6364136223846793005ULL + 1442695040888963407ULL;
    return (lcg_state >> 32) & 0xFFFFFFFFULL;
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
    cand[k][ncand[k]].u = (unsigned long long)v;
    cand[k][ncand[k]].d = (kind == P_F) ? (double)v : 0.0;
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
