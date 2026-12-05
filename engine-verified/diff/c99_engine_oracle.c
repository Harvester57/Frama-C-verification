/* Real C99 ground-truth oracle for Engine_core verification.

   Purpose
   -------
   This file holds small, strictly UB-free C99 test programs for an abstract
   interpreter, and a driver that runs each of them on many concrete inputs
   taken from declared input ranges. For every concrete run it prints the
   inputs and the final value of every observed variable. A differential
   probe analyzes the same program text with the verified Engine_core and
   with live Frama-C Eva, starting from the declared input ranges, and checks
   that every observed final value printed here lies in the abstract
   post-state.

   Build contract: gcc and clang, -std=c99 -O2 / -O0 -Wall -Wextra -Werror;
   the four binaries print byte-identical output. No arguments, no input, no
   environment dependence, no pointer values printed. Only <stdio.h> and
   <string.h>, and only in the driver (after the last program).

   Program grammar (everything a probe needs is between the two markers)
   ---------------------------------------------------------------------
     / * PROG-BEGIN id=<n> name=<ident> * /
     / * IN <param> <lo> <hi> * /          one per parameter, in parameter order
     / * SPECIALS <param> * /              zero or more, after the IN lines
     / * ENDIAN little * /                 optional
     / * OBS <name> <kind> * /             one per observed variable, in slot order
     static void prog_<n>(<T0> <param0>, ..., <Tk> <paramk>)
     {
         <declarations>
         <statements>
         / * EPILOGUE * /
         OBSERVE(0, <name0>);
         ...
         OBSERVE(m, <namem>);
     }
     / * PROG-END id=<n> * /
   (the comment delimiters are written with a space here only because this is
   itself a comment; in the file they are ordinary comments, each alone on
   its line, starting in column 1 for the marker, IN, SPECIALS, ENDIAN, OBS
   and PROG-END lines and indented by four spaces for the EPILOGUE line).

   - Ids are consecutive from 1. Every program has at least one parameter.
   - IN: <lo> and <hi> are decimal integers, the inclusive range of the
     parameter. Every value of the range is representable in the parameter
     type. For a parameter of type double or float the range means: every
     integer-valued input between <lo> and <hi> (the driver never passes a
     non-integer value).
   - SPECIALS <param>: only for a double or float parameter. In addition to
     its IN range the driver passes the five values +0.0, -0.0, +infinity,
     -infinity and a quiet NaN. The abstract input of such a parameter is
     therefore: the integers of [lo, hi], plus both zeros, both infinities
     and NaN.
   - ENDIAN little: the program reads or writes the bytes of an integer
     object through an unsigned char pointer; its results are those of a
     little-endian target (x86_64 here, for both compilers).
   - OBS: <name> is a local variable of the function (never a parameter,
     never an array, struct or pointer). Its value is read where the
     EPILOGUE comment stands. <kind> is one of
       int     signed integer type of at most 32 bits (signed char, short, int)
       uint    unsigned integer type of at most 32 bits
               (unsigned char, unsigned short, unsigned int)
       long    long long
       ulong   unsigned long long
       float   float
       double  double
   - Everything between the opening brace of the function and the EPILOGUE
     comment is the analyzable body. The function has a single exit, at its
     end: bodies contain no return statement. The OBSERVE lines after the
     EPILOGUE comment belong to the driver; OBSERVE(k, <name>) names exactly
     the variable of the k-th OBS line (slots count from 0) and copies it
     into file-scope arrays with plain assignments (no call): for a variable
     of integer type, g_obs_int[k] receives the value converted to
     unsigned long long (the 64-bit pattern printed in the output) and
     g_obs_tag[k] receives 1; for a float or double variable, g_obs_flt[k]
     receives the value converted to double and g_obs_tag[k] receives 2.
     A probe may ignore the epilogue and read the locals at the EPILOGUE
     point instead, or analyze the whole function and read these arrays.
   - Struct types used by bodies are declared once, between the comments
     TYPES-BEGIN and TYPES-END below.
   - The lines call_<n> and desc_<n> that follow each PROG-END belong to the
     driver (typed call thunk, and the table row repeating the IN and OBS
     lines; check.sh-style scripts can cross-check them against the output).

   Analyzable subset used by the bodies
   ------------------------------------
   - Types: signed char, unsigned char, short, unsigned short, int,
     unsigned int, long long, unsigned long long, float, double; one
     dimensional arrays of integers or of structs with a constant size;
     the structs of the TYPES block (integer fields only); pointers to these
     integer and struct types. Never plain char, never long, never
     long double, no unions, no bitfields, no VLAs.
   - Declarations come first in the body, one variable per declaration:
     "T x;", "T x = e;", "T a[N];", "struct S s;", "T *p;", "T *p = e;".
     No initializer lists.
   - Statements: expression statements that are an assignment "lv = e", a
     compound assignment "lv op= e" (+= -= *= /= %= &= |= ^= <<= >>=) or
     "lv++" / "lv--"; if / else; while; do-while; for (init, condition and
     step are each one such statement / one expression, "while (1)" is used
     for unbounded loops); break; continue; blocks. Every branch and loop
     body is a braced block. No function calls, no switch, no goto, no
     return, no comma operator, no conditional operator, no sizeof.
   - Expressions (no side effects inside expressions): integer constants in
     decimal or hexadecimal with the suffixes U, LL, ULL; floating constants
     in decimal notation, with the suffix f for float; variables;
     + - * / %; unary -; & | ^ ~ << >>; < <= > >= == !=; ! && || (short
     circuit); casts between all the scalar types above and from
     "int *" / "unsigned int *" / "short *" to "unsigned char *"; a[e];
     *p; p[e]; *(p + e); p->f; s.f; &x; &a[e]; &s.f; pointer + integer;
     p++ / p-- as statements; == != < between pointers into the same array.
     The minimum int is written (-2147483647 - 1), the minimum long long
     (-9223372036854775807LL - 1). No name from a header appears in a body.

   Behaviour the results depend on
   -------------------------------
   No program has undefined or unspecified behaviour on any input of its
   declared ranges (including the special values): no signed overflow, no
   division or modulo by zero, no INT_MIN / -1, every shift amount within
   [0, width) of the promoted left operand, no left shift of a negative
   value or into the sign bit, no right shift of a negative value, no
   out-of-bounds access, no read of an uninitialized object, every
   floating-to-integer conversion applied to a finite value whose truncation
   fits the target type. The results do depend on these implementation
   properties, common to gcc and clang on x86_64:
   - two's complement; char 8 bits, short 16, int 32, long long 64;
   - conversion of an out-of-range value to a signed integer type is
     modular (C99 6.3.1.3p3 makes it implementation-defined; used on
     purpose, it is a test target);
   - float and double are IEEE-754 binary32 and binary64, evaluated in their
     own format (FLT_EVAL_METHOD 0) with round-to-nearest-even; only
     + - * /, comparisons and conversions are used, and no expression has
     the shape a * b + c, so nothing can be contracted into a fused
     multiply-add;
   - little-endian object representation, only in programs marked
     ENDIAN little.

   Output format
   -------------
   One line per concrete run:
     R <id> <in0> ... <ink> | <name0>=<hex0> ... <namem>=<hexm>
   - <ini>: the value passed for the i-th parameter. Integer parameters and
     integer-valued inputs of floating parameters are printed in decimal.
     The five special inputs of a SPECIALS parameter are printed as 0x
     followed by the 16 lowercase hexadecimal digits of the bit pattern of
     the double value: 0x0000000000000000 (+0.0), 0x8000000000000000 (-0.0),
     0x7ff0000000000000 (+infinity), 0xfff0000000000000 (-infinity),
     0x7ff8000000000000 (NaN). A float parameter receives the conversion of
     that double to float.
   - <hexj>: exactly 16 lowercase hexadecimal digits. Kinds int and long:
     the value sign-extended to 64 bits (two's complement pattern). Kinds
     uint and ulong: the value zero-extended to 64 bits. Kind double: the
     IEEE-754 bit pattern. Kind float: the bit pattern of the value
     converted to double. Every NaN is printed as 7ff8000000000000.
   The last line is "TOTAL <runs>", the number of R lines.

   Input enumeration (deterministic: no time, no addresses, no rand())
   -------------------------------------------------------------------
   When every parameter range has at most 256 values and the product of the
   range sizes (special values included) is at most TUPLE_CAP, the program
   is run on every input tuple of its declared ranges. Otherwise each
   parameter gets a candidate list: the whole range when it is small (at
   most 256 values for a single parameter, 20 with two parameters, 8 with
   more), otherwise lo, lo+1, hi-1, hi, and -1, 0, 1 when in range, plus
   samples drawn from a fixed-seed 64-bit LCG (uniform, small magnitudes,
   and neighbours of powers of two); then the five special values for a
   SPECIALS parameter. The runs are the full cartesian product of the
   candidate lists when it has at most TUPLE_CAP tuples, otherwise the
   tuples made of lo/hi corners followed by RANDOM_TUPLES tuples drawn from
   the candidate lists. The same tuple may be run more than once.
   The driver checks that every program stored exactly its declared
   observation slots and that each stored value fits its declared kind; any
   violation makes the exit status 2. */

#define MAXP 4
#define MAXO 8

/* ------------------------------------------------------------------------
   Observation record (file scope) and the OBSERVE macro
   ------------------------------------------------------------------------ */

static unsigned long long g_obs_int[MAXO];
static double g_obs_flt[MAXO];
static int g_obs_tag[MAXO];

/* Nonzero exactly when the type of v is a floating type (v is not
   evaluated): 1 / 2 is 0 in every integer type and 0.5 in float or double. */
#define OBS_IS_FLOATING(v) ((1 ? 1 : (v)) / 2 != 0)

/* For every integer type the conversion to unsigned long long yields the
   64-bit two's complement pattern of the (sign- or zero-extended) value. */
#define OBSERVE(slot, value)                               \
    do {                                                   \
        if (OBS_IS_FLOATING(value)) {                      \
            g_obs_flt[(slot)] = (double)(value);           \
            g_obs_tag[(slot)] = 2;                         \
        } else {                                           \
            g_obs_int[(slot)] = (unsigned long long)(value); \
            g_obs_tag[(slot)] = 1;                         \
        }                                                  \
    } while (0)

/* ------------------------------------------------------------------------
   Driver table types
   ------------------------------------------------------------------------ */

typedef struct {
    long long i;          /* value of a signed integer parameter */
    unsigned long long u; /* value of an unsigned integer parameter */
    double d;             /* value of a floating parameter */
    int special;          /* 1 for a special floating input */
} arg_t;

enum { P_S, P_U, P_F };
enum { K_INT, K_UINT, K_LONG, K_ULONG, K_FLOAT, K_DOUBLE };

typedef struct {
    const char *name;
    int kind;
    unsigned long long lo; /* two's complement pattern of the bound */
    unsigned long long hi;
    int specials;
} param_desc_t;

typedef struct {
    const char *name;
    int kind;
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
    {name, P_S, (unsigned long long)(long long)(lo), (unsigned long long)(long long)(hi), 0}
#define PU(name, lo, hi) {name, P_U, lo, hi, 0}
#define PF(name, lo, hi, sp) \
    {name, P_F, (unsigned long long)(long long)(lo), (unsigned long long)(long long)(hi), sp}

/* TYPES-BEGIN */
struct pair {
    int a;
    int b;
};
struct mixed {
    unsigned char c;
    short s;
    int i;
    long long l;
    unsigned int u;
};
struct cell {
    short k;
    unsigned char v;
};
/* TYPES-END */

/* ========================================================================
   Group 1: loops (programs 1 to 28)
   ======================================================================== */

/* Counting up with <, accumulating a sum. */
/* PROG-BEGIN id=1 name=loop_up_lt */
/* IN n 0 20 */
/* OBS i int */
/* OBS s int */
static void prog_1(int n)
{
    int i = 0;
    int s = 0;
    while (i < n) {
        s += i;
        i++;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
}
/* PROG-END id=1 */
static void call_1(const arg_t *a) { prog_1((int)a[0].i); }
static const prog_desc_t desc_1 = {1, "loop_up_lt", call_1, 1, {PS("n", 0, 20)}, 2, {{"i", K_INT}, {"s", K_INT}}};

/* Counting up with <=, from 1, bound possibly below the start. */
/* PROG-BEGIN id=2 name=loop_up_le */
/* IN n -3 12 */
/* OBS i int */
/* OBS s int */
static void prog_2(int n)
{
    int i;
    int s = 0;
    for (i = 1; i <= n; i++) {
        s += 2;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
}
/* PROG-END id=2 */
static void call_2(const arg_t *a) { prog_2((int)a[0].i); }
static const prog_desc_t desc_2 = {2, "loop_up_le", call_2, 1, {PS("n", -3, 12)}, 2, {{"i", K_INT}, {"s", K_INT}}};

/* Exit by disequality. */
/* PROG-BEGIN id=3 name=loop_ne */
/* IN n 0 15 */
/* OBS i int */
/* OBS s int */
static void prog_3(int n)
{
    int i = 0;
    int s = 0;
    while (i != n) {
        i++;
        s += 3;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
}
/* PROG-END id=3 */
static void call_3(const arg_t *a) { prog_3((int)a[0].i); }
static const prog_desc_t desc_3 = {3, "loop_ne", call_3, 1, {PS("n", 0, 15)}, 2, {{"i", K_INT}, {"s", K_INT}}};

/* Counting down with >, start possibly negative. */
/* PROG-BEGIN id=4 name=loop_down_gt */
/* IN n -5 30 */
/* OBS i int */
/* OBS c int */
static void prog_4(int n)
{
    int i = n;
    int c = 0;
    while (i > 0) {
        i--;
        c++;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, c);
}
/* PROG-END id=4 */
static void call_4(const arg_t *a) { prog_4((int)a[0].i); }
static const prog_desc_t desc_4 = {4, "loop_down_gt", call_4, 1, {PS("n", -5, 30)}, 2, {{"i", K_INT}, {"c", K_INT}}};

/* Counting down with >= and a step of 3: exits at -3, -2 or -1. */
/* PROG-BEGIN id=5 name=loop_down_ge_step */
/* IN n 0 25 */
/* OBS i int */
/* OBS c int */
static void prog_5(int n)
{
    int i;
    int c = 0;
    for (i = n; i >= 0; i -= 3) {
        c++;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, c);
}
/* PROG-END id=5 */
static void call_5(const arg_t *a) { prog_5((int)a[0].i); }
static const prog_desc_t desc_5 = {5, "loop_down_ge_step", call_5, 1, {PS("n", 0, 25)}, 2, {{"i", K_INT}, {"c", K_INT}}};

/* Off-by-one bounds: i < n + 1 upwards, j >= 1 downwards. */
/* PROG-BEGIN id=6 name=loop_off_by_one */
/* IN n 0 10 */
/* OBS i int */
/* OBS j int */
/* OBS s int */
/* OBS t int */
static void prog_6(int n)
{
    int i;
    int j;
    int s = 0;
    int t = 0;
    for (i = 0; i < n + 1; i++) {
        s += i;
    }
    for (j = n; j >= 1; j--) {
        t += j;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, s);
    OBSERVE(3, t);
}
/* PROG-END id=6 */
static void call_6(const arg_t *a) { prog_6((int)a[0].i); }
static const prog_desc_t desc_6 = {6, "loop_off_by_one", call_6, 1, {PS("n", 0, 10)}, 4, {{"i", K_INT}, {"j", K_INT}, {"s", K_INT}, {"t", K_INT}}};

/* Rectangular nested loops. */
/* PROG-BEGIN id=7 name=loop_nested_rect */
/* IN n 0 8 */
/* IN m 0 8 */
/* OBS i int */
/* OBS j int */
/* OBS c int */
/* OBS s int */
static void prog_7(int n, int m)
{
    int i;
    int j = 0;
    int c = 0;
    int s = 0;
    for (i = 0; i < n; i++) {
        for (j = 0; j < m; j++) {
            c++;
            s += i * j;
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, c);
    OBSERVE(3, s);
}
/* PROG-END id=7 */
static void call_7(const arg_t *a) { prog_7((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_7 = {7, "loop_nested_rect", call_7, 2, {PS("n", 0, 8), PS("m", 0, 8)}, 4, {{"i", K_INT}, {"j", K_INT}, {"c", K_INT}, {"s", K_INT}}};

/* Triangular nested loops: the inner start depends on the outer counter. */
/* PROG-BEGIN id=8 name=loop_nested_tri */
/* IN n 0 12 */
/* OBS i int */
/* OBS c int */
static void prog_8(int n)
{
    int i;
    int j;
    int c = 0;
    for (i = 0; i < n; i++) {
        for (j = i; j < n; j++) {
            c++;
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, c);
}
/* PROG-END id=8 */
static void call_8(const arg_t *a) { prog_8((int)a[0].i); }
static const prog_desc_t desc_8 = {8, "loop_nested_tri", call_8, 1, {PS("n", 0, 12)}, 2, {{"i", K_INT}, {"c", K_INT}}};

/* Loop left by break on an input-dependent condition. */
/* PROG-BEGIN id=9 name=loop_break */
/* IN n 0 100 */
/* IN k 0 50 */
/* OBS i int */
/* OBS s int */
static void prog_9(int n, int k)
{
    int i;
    int s = 0;
    for (i = 0; i < n; i++) {
        if (i * i > k) {
            break;
        }
        s += i;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
}
/* PROG-END id=9 */
static void call_9(const arg_t *a) { prog_9((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_9 = {9, "loop_break", call_9, 2, {PS("n", 0, 100), PS("k", 0, 50)}, 2, {{"i", K_INT}, {"s", K_INT}}};

/* Loop with continue. */
/* PROG-BEGIN id=10 name=loop_continue */
/* IN n 0 40 */
/* OBS i int */
/* OBS s int */
/* OBS c int */
static void prog_10(int n)
{
    int i;
    int s = 0;
    int c = 0;
    for (i = 0; i < n; i++) {
        if (i % 3 == 0) {
            continue;
        }
        s += i;
        c++;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
    OBSERVE(2, c);
}
/* PROG-END id=10 */
static void call_10(const arg_t *a) { prog_10((int)a[0].i); }
static const prog_desc_t desc_10 = {10, "loop_continue", call_10, 1, {PS("n", 0, 40)}, 3, {{"i", K_INT}, {"s", K_INT}, {"c", K_INT}}};

/* Unbounded loop with two breaks and a continue. */
/* PROG-BEGIN id=11 name=loop_break_continue */
/* IN n 0 60 */
/* IN t 0 200 */
/* OBS i int */
/* OBS s int */
static void prog_11(int n, int t)
{
    int i = 0;
    int s = 0;
    while (1) {
        i++;
        if (i > n) {
            break;
        }
        if ((i & 1) == 0) {
            continue;
        }
        s += i;
        if (s > t) {
            break;
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
}
/* PROG-END id=11 */
static void call_11(const arg_t *a) { prog_11((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_11 = {11, "loop_break_continue", call_11, 2, {PS("n", 0, 60), PS("t", 0, 200)}, 2, {{"i", K_INT}, {"s", K_INT}}};

/* Exit state depends on the input: bounded 3x+1 iteration. With at most 30
   steps from x <= 250 the value stays below 2000000. */
/* PROG-BEGIN id=12 name=loop_input_exit */
/* IN x 1 250 */
/* OBS v int */
/* OBS steps int */
static void prog_12(int x)
{
    int v = x;
    int steps = 0;
    while (v != 1 && steps < 30) {
        if (v % 2 == 0) {
            v = v / 2;
        } else {
            v = 3 * v + 1;
        }
        steps++;
    }
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, steps);
}
/* PROG-END id=12 */
static void call_12(const arg_t *a) { prog_12((int)a[0].i); }
static const prog_desc_t desc_12 = {12, "loop_input_exit", call_12, 1, {PS("x", 1, 250)}, 2, {{"v", K_INT}, {"steps", K_INT}}};

/* Loops that never execute. */
/* PROG-BEGIN id=13 name=loop_never */
/* IN n 0 5 */
/* OBS i int */
/* OBS j int */
/* OBS s int */
static void prog_13(int n)
{
    int i = 10;
    int j;
    int s = 7;
    while (i < n) {
        s = 0;
        i++;
    }
    for (j = n; j < 0; j++) {
        s += 100;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, s);
}
/* PROG-END id=13 */
static void call_13(const arg_t *a) { prog_13((int)a[0].i); }
static const prog_desc_t desc_13 = {13, "loop_never", call_13, 1, {PS("n", 0, 5)}, 3, {{"i", K_INT}, {"j", K_INT}, {"s", K_INT}}};

/* do-while: the body runs once even when the bound is not positive. */
/* PROG-BEGIN id=14 name=loop_do_while */
/* IN n -4 9 */
/* OBS i int */
/* OBS s int */
static void prog_14(int n)
{
    int i = 0;
    int s = 0;
    do {
        i++;
        s += n;
    } while (i < n);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
}
/* PROG-END id=14 */
static void call_14(const arg_t *a) { prog_14((int)a[0].i); }
static const prog_desc_t desc_14 = {14, "loop_do_while", call_14, 1, {PS("n", -4, 9)}, 2, {{"i", K_INT}, {"s", K_INT}}};

/* do-while counting decimal digits of an unsigned value. */
/* PROG-BEGIN id=15 name=loop_do_while_digits */
/* IN x 0 4294967295 */
/* OBS v uint */
/* OBS d int */
static void prog_15(unsigned int x)
{
    unsigned int v = x;
    int d = 0;
    do {
        v = v / 10U;
        d++;
    } while (v != 0U);
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, d);
}
/* PROG-END id=15 */
static void call_15(const arg_t *a) { prog_15((unsigned int)a[0].u); }
static const prog_desc_t desc_15 = {15, "loop_do_while_digits", call_15, 1, {PU("x", 0ULL, 4294967295ULL)}, 2, {{"v", K_UINT}, {"d", K_INT}}};

/* unsigned char accumulator wrapping modulo 256. */
/* PROG-BEGIN id=16 name=loop_uchar_accum_wrap */
/* IN start 0 255 */
/* IN k 0 40 */
/* OBS c uint */
/* OBS i int */
static void prog_16(unsigned char start, int k)
{
    unsigned char c = start;
    int i;
    for (i = 0; i < k; i++) {
        c += 7;
    }
    /* EPILOGUE */
    OBSERVE(0, c);
    OBSERVE(1, i);
}
/* PROG-END id=16 */
static void call_16(const arg_t *a) { prog_16((unsigned char)a[0].u, (int)a[1].i); }
static const prog_desc_t desc_16 = {16, "loop_uchar_accum_wrap", call_16, 2, {PU("start", 0ULL, 255ULL), PS("k", 0, 40)}, 2, {{"c", K_UINT}, {"i", K_INT}}};

/* unsigned char counter wrapping through 255 to reach its exit value. */
/* PROG-BEGIN id=17 name=loop_uchar_counter_wrap */
/* IN start 0 255 */
/* OBS i uint */
/* OBS cnt int */
static void prog_17(unsigned char start)
{
    unsigned char i = start;
    int cnt = 0;
    while (i != 3) {
        i++;
        cnt++;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, cnt);
}
/* PROG-END id=17 */
static void call_17(const arg_t *a) { prog_17((unsigned char)a[0].u); }
static const prog_desc_t desc_17 = {17, "loop_uchar_counter_wrap", call_17, 1, {PU("start", 0ULL, 255ULL)}, 2, {{"i", K_UINT}, {"cnt", K_INT}}};

/* unsigned int decrementing through 0 down to 4294967293. */
/* PROG-BEGIN id=18 name=loop_unsigned_through_zero */
/* IN n 0 20 */
/* OBS u uint */
/* OBS c int */
static void prog_18(unsigned int n)
{
    unsigned int u = n;
    int c = 0;
    while (u != 0xFFFFFFFDU) {
        u--;
        c++;
    }
    /* EPILOGUE */
    OBSERVE(0, u);
    OBSERVE(1, c);
}
/* PROG-END id=18 */
static void call_18(const arg_t *a) { prog_18((unsigned int)a[0].u); }
static const prog_desc_t desc_18 = {18, "loop_unsigned_through_zero", call_18, 1, {PU("n", 0ULL, 20ULL)}, 2, {{"u", K_UINT}, {"c", K_INT}}};

/* unsigned int stepping down by 7: the loop ends when the counter wraps
   above the bound. */
/* PROG-BEGIN id=19 name=loop_unsigned_wrap_exit */
/* IN n 0 60 */
/* OBS u uint */
/* OBS c int */
static void prog_19(unsigned int n)
{
    unsigned int u;
    int c = 0;
    for (u = n; u < 100U; u -= 7U) {
        c++;
    }
    /* EPILOGUE */
    OBSERVE(0, u);
    OBSERVE(1, c);
}
/* PROG-END id=19 */
static void call_19(const arg_t *a) { prog_19((unsigned int)a[0].u); }
static const prog_desc_t desc_19 = {19, "loop_unsigned_wrap_exit", call_19, 1, {PU("n", 0ULL, 60ULL)}, 2, {{"u", K_UINT}, {"c", K_INT}}};

/* Sum and product within int range (12! = 479001600). */
/* PROG-BEGIN id=20 name=loop_sum_product */
/* IN n 0 12 */
/* OBS i int */
/* OBS s int */
/* OBS p int */
static void prog_20(int n)
{
    int i;
    int s = 0;
    int p = 1;
    for (i = 1; i <= n; i++) {
        s += i;
        p *= i;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
    OBSERVE(2, p);
}
/* PROG-END id=20 */
static void call_20(const arg_t *a) { prog_20((int)a[0].i); }
static const prog_desc_t desc_20 = {20, "loop_sum_product", call_20, 1, {PS("n", 0, 12)}, 3, {{"i", K_INT}, {"s", K_INT}, {"p", K_INT}}};

/* Factorial in unsigned long long: wraps modulo 2^64 from 21! on. */
/* PROG-BEGIN id=21 name=loop_ull_product_wrap */
/* IN n 0 30 */
/* OBS i int */
/* OBS f ulong */
static void prog_21(int n)
{
    int i;
    unsigned long long f = 1ULL;
    for (i = 1; i <= n; i++) {
        f *= (unsigned long long)i;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, f);
}
/* PROG-END id=21 */
static void call_21(const arg_t *a) { prog_21((int)a[0].i); }
static const prog_desc_t desc_21 = {21, "loop_ull_product_wrap", call_21, 1, {PS("n", 0, 30)}, 2, {{"i", K_INT}, {"f", K_ULONG}}};

/* Two counters moving towards each other. */
/* PROG-BEGIN id=22 name=loop_two_counters */
/* IN n 0 50 */
/* OBS i int */
/* OBS j int */
static void prog_22(int n)
{
    int i = 0;
    int j = n;
    while (i < j) {
        i++;
        j--;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
}
/* PROG-END id=22 */
static void call_22(const arg_t *a) { prog_22((int)a[0].i); }
static const prog_desc_t desc_22 = {22, "loop_two_counters", call_22, 1, {PS("n", 0, 50)}, 2, {{"i", K_INT}, {"j", K_INT}}};

/* Two interdependent variables (subtractive gcd) with a step cap; a = 0
   never converges and stops on the cap. */
/* PROG-BEGIN id=23 name=loop_interdependent */
/* IN a 0 30 */
/* IN b 1 30 */
/* OBS x int */
/* OBS y int */
/* OBS k int */
static void prog_23(int a, int b)
{
    int x = a;
    int y = b;
    int k = 0;
    while (x != y && k < 100) {
        if (x > y) {
            x -= y;
        } else {
            y -= x;
        }
        k++;
    }
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, y);
    OBSERVE(2, k);
}
/* PROG-END id=23 */
static void call_23(const arg_t *a) { prog_23((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_23 = {23, "loop_interdependent", call_23, 2, {PS("a", 0, 30), PS("b", 1, 30)}, 3, {{"x", K_INT}, {"y", K_INT}, {"k", K_INT}}};

/* long long counter and accumulator beyond 32 bits. */
/* PROG-BEGIN id=24 name=loop_long_counter */
/* IN n 0 1000 */
/* OBS i long */
/* OBS s long */
static void prog_24(long long n)
{
    long long i;
    long long s = 0LL;
    for (i = n; i < n + 5LL; i++) {
        s += i * 1000000007LL;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
}
/* PROG-END id=24 */
static void call_24(const arg_t *a) { prog_24(a[0].i); }
static const prog_desc_t desc_24 = {24, "loop_long_counter", call_24, 1, {PS("n", 0, 1000)}, 2, {{"i", K_LONG}, {"s", K_LONG}}};

/* short counter with a step of 13 (ends in [100, 112]). */
/* PROG-BEGIN id=25 name=loop_short_counter */
/* IN n -100 100 */
/* OBS v int */
/* OBS c int */
static void prog_25(short n)
{
    short v = n;
    int c = 0;
    while (v < 100) {
        v += 13;
        c++;
    }
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, c);
}
/* PROG-END id=25 */
static void call_25(const arg_t *a) { prog_25((short)a[0].i); }
static const prog_desc_t desc_25 = {25, "loop_short_counter", call_25, 1, {PS("n", -100, 100)}, 2, {{"v", K_INT}, {"c", K_INT}}};

/* Geometric growth in unsigned int until a threshold. */
/* PROG-BEGIN id=26 name=loop_multiply_until */
/* IN x 1 100 */
/* OBS v uint */
/* OBS c int */
static void prog_26(unsigned int x)
{
    unsigned int v = x;
    int c = 0;
    while (v < 1000000U) {
        v *= 3U;
        c++;
    }
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, c);
}
/* PROG-END id=26 */
static void call_26(const arg_t *a) { prog_26((unsigned int)a[0].u); }
static const prog_desc_t desc_26 = {26, "loop_multiply_until", call_26, 1, {PU("x", 1ULL, 100ULL)}, 2, {{"v", K_UINT}, {"c", K_INT}}};

/* Nested loops, break in the inner and in the outer loop. */
/* PROG-BEGIN id=27 name=loop_nested_break */
/* IN n 0 9 */
/* IN t 0 30 */
/* OBS i int */
/* OBS j int */
/* OBS c int */
static void prog_27(int n, int t)
{
    int i;
    int j = 0;
    int c = 0;
    for (i = 0; i < n; i++) {
        for (j = 0; j < n; j++) {
            if (i + j > t) {
                break;
            }
            c++;
        }
        if (c > 40) {
            break;
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, c);
}
/* PROG-END id=27 */
static void call_27(const arg_t *a) { prog_27((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_27 = {27, "loop_nested_break", call_27, 2, {PS("n", 0, 9), PS("t", 0, 30)}, 3, {{"i", K_INT}, {"j", K_INT}, {"c", K_INT}}};

/* signed char counter close to its upper bound (ends in [120, 124]). */
/* PROG-BEGIN id=28 name=loop_schar_counter */
/* IN n -128 127 */
/* OBS c int */
/* OBS k int */
static void prog_28(signed char n)
{
    signed char c = n;
    int k = 0;
    while (c < 120) {
        c += 5;
        k++;
    }
    /* EPILOGUE */
    OBSERVE(0, c);
    OBSERVE(1, k);
}
/* PROG-END id=28 */
static void call_28(const arg_t *a) { prog_28((signed char)a[0].i); }
static const prog_desc_t desc_28 = {28, "loop_schar_counter", call_28, 1, {PS("n", -128, 127)}, 2, {{"c", K_INT}, {"k", K_INT}}};

/* ========================================================================
   Group 2: branches (programs 29 to 46)
   ======================================================================== */

/* int against unsigned int with negative inputs, conversions explicit. */
/* PROG-BEGIN id=29 name=br_signed_unsigned_cmp */
/* IN x -10 10 */
/* IN u 0 10 */
/* OBS r int */
static void prog_29(int x, unsigned int u)
{
    int r = 0;
    if ((unsigned int)x < u) {
        r += 1;
    }
    if (x < (int)u) {
        r += 2;
    }
    if ((unsigned int)x > 2147483647U) {
        r += 4;
    }
    /* EPILOGUE */
    OBSERVE(0, r);
}
/* PROG-END id=29 */
static void call_29(const arg_t *a) { prog_29((int)a[0].i, (unsigned int)a[1].u); }
static const prog_desc_t desc_29 = {29, "br_signed_unsigned_cmp", call_29, 2, {PS("x", -10, 10), PU("u", 0ULL, 10ULL)}, 1, {{"r", K_INT}}};

/* Usual arithmetic conversions: an int operand implicitly converted to
   unsigned int, a long long operand to unsigned long long. */
/* PROG-BEGIN id=30 name=br_mixed_arith_conv */
/* IN x -20 20 */
/* IN u 0 20 */
/* OBS d uint */
/* OBS m ulong */
/* OBS r int */
static void prog_30(int x, unsigned int u)
{
    unsigned int d;
    long long w = x;
    unsigned long long uw = u;
    unsigned long long m;
    int r = 0;
    d = u + x;
    if (d > 1000U) {
        r += 1;
    }
    if (x + u < u) {
        r += 2;
    }
    m = uw + w;
    if (m > 0xFFFFFFFFULL) {
        r += 4;
    }
    /* EPILOGUE */
    OBSERVE(0, d);
    OBSERVE(1, m);
    OBSERVE(2, r);
}
/* PROG-END id=30 */
static void call_30(const arg_t *a) { prog_30((int)a[0].i, (unsigned int)a[1].u); }
static const prog_desc_t desc_30 = {30, "br_mixed_arith_conv", call_30, 2, {PS("x", -20, 20), PU("u", 0ULL, 20ULL)}, 3, {{"d", K_UINT}, {"m", K_ULONG}, {"r", K_INT}}};

/* Comparisons after narrowing casts (modular conversions). */
/* PROG-BEGIN id=31 name=br_narrow_cmp */
/* IN x -70000 70000 */
/* OBS s int */
/* OBS c uint */
/* OBS sc int */
/* OBS r int */
static void prog_31(int x)
{
    short s = (short)x;
    unsigned char c = (unsigned char)x;
    signed char sc = (signed char)x;
    int r = 0;
    if (s < 0) {
        r += 1;
    }
    if (c > 200) {
        r += 2;
    }
    if (sc == -1) {
        r += 4;
    }
    if (s == x) {
        r += 8;
    }
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, c);
    OBSERVE(2, sc);
    OBSERVE(3, r);
}
/* PROG-END id=31 */
static void call_31(const arg_t *a) { prog_31((int)a[0].i); }
static const prog_desc_t desc_31 = {31, "br_narrow_cmp", call_31, 1, {PS("x", -70000, 70000)}, 4, {{"s", K_INT}, {"c", K_UINT}, {"sc", K_INT}, {"r", K_INT}}};

/* Logical negation as a guard and as a value. */
/* PROG-BEGIN id=32 name=br_not */
/* IN x -3 3 */
/* IN y -3 3 */
/* OBS a int */
/* OBS b int */
/* OBS n int */
/* OBS nn int */
static void prog_32(int x, int y)
{
    int a;
    int b;
    int n;
    int nn;
    if (!x) {
        a = 1;
    } else {
        a = 0;
    }
    if (!(x < y)) {
        b = 1;
    } else {
        b = 0;
    }
    n = !x + !y;
    nn = !!x;
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
    OBSERVE(2, n);
    OBSERVE(3, nn);
}
/* PROG-END id=32 */
static void call_32(const arg_t *a) { prog_32((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_32 = {32, "br_not", call_32, 2, {PS("x", -3, 3), PS("y", -3, 3)}, 4, {{"a", K_INT}, {"b", K_INT}, {"n", K_INT}, {"nn", K_INT}}};

/* Short-circuit &&: the division is only evaluated when the divisor is not
   zero. */
/* PROG-BEGIN id=33 name=br_short_circuit_and */
/* IN x -5 5 */
/* IN y -5 5 */
/* OBS r int */
/* OBS q int */
static void prog_33(int x, int y)
{
    int r = 0;
    int q = 0;
    if (y != 0 && x / y > 1) {
        r = 1;
    }
    if (x > 0 && y > 0 && x + y < 6) {
        q = x + y;
    }
    if (y != 0 && x % y == 0 && x != 0) {
        r += 2;
    }
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, q);
}
/* PROG-END id=33 */
static void call_33(const arg_t *a) { prog_33((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_33 = {33, "br_short_circuit_and", call_33, 2, {PS("x", -5, 5), PS("y", -5, 5)}, 2, {{"r", K_INT}, {"q", K_INT}}};

/* Short-circuit ||: the modulo is only evaluated when the divisor is not
   zero; the else branch knows y != 0. */
/* PROG-BEGIN id=34 name=br_short_circuit_or */
/* IN x -5 5 */
/* IN y -5 5 */
/* OBS r int */
/* OBS g int */
static void prog_34(int x, int y)
{
    int r;
    int g = 0;
    if (y == 0 || x % y == 0) {
        r = 1;
    } else {
        r = x % y;
    }
    if (x < -2 || x > 2 || y == x) {
        g = 1;
    }
    if (!(x == 0 || y == 0)) {
        g += 2;
    }
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, g);
}
/* PROG-END id=34 */
static void call_34(const arg_t *a) { prog_34((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_34 = {34, "br_short_circuit_or", call_34, 2, {PS("x", -5, 5), PS("y", -5, 5)}, 2, {{"r", K_INT}, {"g", K_INT}}};

/* Nested ifs refining the same variable. */
/* PROG-BEGIN id=35 name=br_nested_refine */
/* IN x -100 100 */
/* OBS r int */
static void prog_35(int x)
{
    int r;
    if (x > 10) {
        if (x < 50) {
            if (x != 30) {
                r = x - 10;
            } else {
                r = -1;
            }
        } else {
            r = 50;
        }
    } else {
        if (x >= -10) {
            r = x * x;
        } else {
            r = -x;
        }
    }
    /* EPILOGUE */
    OBSERVE(0, r);
}
/* PROG-END id=35 */
static void call_35(const arg_t *a) { prog_35((int)a[0].i); }
static const prog_desc_t desc_35 = {35, "br_nested_refine", call_35, 1, {PS("x", -100, 100)}, 1, {{"r", K_INT}}};

/* Equality and disequality guards between two variables and constants. */
/* PROG-BEGIN id=36 name=br_eq_diseq */
/* IN x 0 9 */
/* IN y 0 9 */
/* OBS r int */
/* OBS z int */
static void prog_36(int x, int y)
{
    int r;
    int z;
    if (x == y) {
        r = 1;
    } else {
        if (x != y + 1) {
            r = 2;
        } else {
            r = 3;
        }
    }
    if (x == 5) {
        z = y;
    } else {
        z = x;
    }
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, z);
}
/* PROG-END id=36 */
static void call_36(const arg_t *a) { prog_36((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_36 = {36, "br_eq_diseq", call_36, 2, {PS("x", 0, 9), PS("y", 0, 9)}, 2, {{"r", K_INT}, {"z", K_INT}}};

/* Clamping by two successive guards, then a cube that needs the clamp. */
/* PROG-BEGIN id=37 name=br_clamp_cube */
/* IN x -1000 1000 */
/* OBS v int */
/* OBS y int */
static void prog_37(int x)
{
    int v = x;
    int y;
    if (v < -50) {
        v = -50;
    }
    if (v > 50) {
        v = 50;
    }
    y = v * v * v;
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, y);
}
/* PROG-END id=37 */
static void call_37(const arg_t *a) { prog_37((int)a[0].i); }
static const prog_desc_t desc_37 = {37, "br_clamp_cube", call_37, 1, {PS("x", -1000, 1000)}, 2, {{"v", K_INT}, {"y", K_INT}}};

/* Comparison and logical operators used as values. */
/* PROG-BEGIN id=38 name=br_logic_values */
/* IN x -4 4 */
/* IN y -4 4 */
/* OBS a int */
/* OBS b int */
/* OBS c int */
/* OBS d int */
/* OBS e int */
static void prog_38(int x, int y)
{
    int a;
    int b;
    int c;
    int d;
    int e;
    a = x < y;
    b = (x == y) + (x != y) * 2;
    c = (x && y);
    d = (x || y);
    e = !x;
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
    OBSERVE(2, c);
    OBSERVE(3, d);
    OBSERVE(4, e);
}
/* PROG-END id=38 */
static void call_38(const arg_t *a) { prog_38((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_38 = {38, "br_logic_values", call_38, 2, {PS("x", -4, 4), PS("y", -4, 4)}, 5, {{"a", K_INT}, {"b", K_INT}, {"c", K_INT}, {"d", K_INT}, {"e", K_INT}}};

/* Guards over the whole unsigned int range, with wraparound at both ends. */
/* PROG-BEGIN id=39 name=br_unsigned_range */
/* IN u 0 4294967295 */
/* OBS r int */
/* OBS h uint */
static void prog_39(unsigned int u)
{
    int r = 0;
    unsigned int h;
    if (u > 0x7FFFFFFFU) {
        r += 1;
    }
    if (u - 1U > u) {
        r += 2;
    }
    if (u + 1U == 0U) {
        r += 4;
    }
    h = u >> 31;
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, h);
}
/* PROG-END id=39 */
static void call_39(const arg_t *a) { prog_39((unsigned int)a[0].u); }
static const prog_desc_t desc_39 = {39, "br_unsigned_range", call_39, 1, {PU("u", 0ULL, 4294967295ULL)}, 2, {{"r", K_INT}, {"h", K_UINT}}};

/* The six comparisons on double, with zeros, infinities and NaN. */
/* PROG-BEGIN id=40 name=br_double_cmp */
/* IN x -8 8 */
/* IN y -2 2 */
/* SPECIALS x */
/* SPECIALS y */
/* OBS r int */
static void prog_40(double x, double y)
{
    int r = 0;
    if (x < y) {
        r += 1;
    }
    if (x <= y) {
        r += 2;
    }
    if (x == y) {
        r += 4;
    }
    if (x != y) {
        r += 8;
    }
    if (x > y) {
        r += 16;
    }
    if (x >= y) {
        r += 32;
    }
    if (!(x < y)) {
        r += 64;
    }
    /* EPILOGUE */
    OBSERVE(0, r);
}
/* PROG-END id=40 */
static void call_40(const arg_t *a) { prog_40(a[0].d, a[1].d); }
static const prog_desc_t desc_40 = {40, "br_double_cmp", call_40, 2, {PF("x", -8, 8, 1), PF("y", -2, 2, 1)}, 1, {{"r", K_INT}}};

/* Signed zeros: -0.0 == 0.0 holds, x + 0.0 turns -0.0 into +0.0, the sum of
   two negative zeros stays negative, x - x is +0.0 or NaN. */
/* PROG-BEGIN id=41 name=br_double_zero */
/* IN x -3 3 */
/* SPECIALS x */
/* OBS z int */
/* OBS e int */
/* OBS p double */
/* OBS q double */
/* OBS m2 double */
static void prog_41(double x)
{
    double mz = -0.0;
    int z;
    int e;
    double p;
    double q;
    double m2;
    if (x == 0.0) {
        z = 1;
    } else {
        z = 0;
    }
    if (mz == 0.0) {
        e = 1;
    } else {
        e = 0;
    }
    p = x + 0.0;
    q = x - x;
    m2 = mz + mz;
    /* EPILOGUE */
    OBSERVE(0, z);
    OBSERVE(1, e);
    OBSERVE(2, p);
    OBSERVE(3, q);
    OBSERVE(4, m2);
}
/* PROG-END id=41 */
static void call_41(const arg_t *a) { prog_41(a[0].d); }
static const prog_desc_t desc_41 = {41, "br_double_zero", call_41, 1, {PF("x", -3, 3, 1)}, 5, {{"z", K_INT}, {"e", K_INT}, {"p", K_DOUBLE}, {"q", K_DOUBLE}, {"m2", K_DOUBLE}}};

/* NaN conditions: x != x, sign classification, negated comparison, and a
   finiteness test. */
/* PROG-BEGIN id=42 name=br_double_nan */
/* IN x -5 5 */
/* SPECIALS x */
/* OBS isn int */
/* OBS s int */
/* OBS t int */
/* OBS o int */
static void prog_42(double x)
{
    int isn;
    int s;
    int t = 0;
    int o;
    if (x != x) {
        isn = 1;
    } else {
        isn = 0;
    }
    if (x < 0.0) {
        s = -1;
    } else {
        if (x > 0.0) {
            s = 1;
        } else {
            s = 0;
        }
    }
    if (!(x >= 1.0)) {
        t = 1;
    }
    if (x == x && x - x == 0.0) {
        o = 1;
    } else {
        o = 0;
    }
    /* EPILOGUE */
    OBSERVE(0, isn);
    OBSERVE(1, s);
    OBSERVE(2, t);
    OBSERVE(3, o);
}
/* PROG-END id=42 */
static void call_42(const arg_t *a) { prog_42(a[0].d); }
static const prog_desc_t desc_42 = {42, "br_double_nan", call_42, 1, {PF("x", -5, 5, 1)}, 4, {{"isn", K_INT}, {"s", K_INT}, {"t", K_INT}, {"o", K_INT}}};

/* Clamping a double (NaN passes both guards unchanged), then a conversion
   to int guarded by a condition that is false for NaN. */
/* PROG-BEGIN id=43 name=br_double_clamp */
/* IN x -100 100 */
/* SPECIALS x */
/* OBS y double */
/* OBS k int */
static void prog_43(double x)
{
    double y = x;
    int k;
    if (y < -10.0) {
        y = -10.0;
    }
    if (y > 10.0) {
        y = 10.0;
    }
    if (y >= -10.0 && y <= 10.0) {
        k = (int)y;
    } else {
        k = 99;
    }
    /* EPILOGUE */
    OBSERVE(0, y);
    OBSERVE(1, k);
}
/* PROG-END id=43 */
static void call_43(const arg_t *a) { prog_43(a[0].d); }
static const prog_desc_t desc_43 = {43, "br_double_clamp", call_43, 1, {PF("x", -100, 100, 1)}, 2, {{"y", K_DOUBLE}, {"k", K_INT}}};

/* Single precision: exact scaling, an inexact addition, comparisons. */
/* PROG-BEGIN id=44 name=br_float_single */
/* IN f -20 20 */
/* SPECIALS f */
/* OBS g float */
/* OBS h float */
/* OBS r int */
static void prog_44(float f)
{
    float g;
    float h;
    int r = 0;
    g = f * 0.5f;
    h = f + 0.1f;
    if (g > 3.25f) {
        r += 1;
    }
    if (h < f) {
        r += 2;
    }
    if (h == f) {
        r += 4;
    }
    /* EPILOGUE */
    OBSERVE(0, g);
    OBSERVE(1, h);
    OBSERVE(2, r);
}
/* PROG-END id=44 */
static void call_44(const arg_t *a) { prog_44((float)a[0].d); }
static const prog_desc_t desc_44 = {44, "br_float_single", call_44, 1, {PF("f", -20, 20, 1)}, 3, {{"g", K_FLOAT}, {"h", K_FLOAT}, {"r", K_INT}}};

/* Guards isolating the extreme int values before a negation and an
   increment. */
/* PROG-BEGIN id=45 name=br_int_extremes */
/* IN x -2147483648 2147483647 */
/* OBS r int */
/* OBS a int */
/* OBS b int */
static void prog_45(int x)
{
    int r;
    int a = 0;
    int b;
    if (x == (-2147483647 - 1)) {
        r = 1;
    } else {
        if (x < 0) {
            a = -x;
            r = 2;
        } else {
            a = x;
            r = 3;
        }
    }
    if (x > 2147483646) {
        b = x;
    } else {
        b = x + 1;
    }
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, a);
    OBSERVE(2, b);
}
/* PROG-END id=45 */
static void call_45(const arg_t *a) { prog_45((int)a[0].i); }
static const prog_desc_t desc_45 = {45, "br_int_extremes", call_45, 1, {PS("x", (-2147483647 - 1), 2147483647)}, 3, {{"r", K_INT}, {"a", K_INT}, {"b", K_INT}}};

/* 64-bit comparisons, signed against unsigned, over the full ranges. */
/* PROG-BEGIN id=46 name=br_ll_ull_cmp */
/* IN a 0 18446744073709551615 */
/* IN b -9223372036854775808 9223372036854775807 */
/* OBS r int */
/* OBS ub ulong */
/* OBS hi uint */
static void prog_46(unsigned long long a, long long b)
{
    int r = 0;
    unsigned long long ub;
    unsigned int hi;
    if (a > 0x7FFFFFFFFFFFFFFFULL) {
        r += 1;
    }
    if (b < 0LL) {
        r += 2;
    }
    ub = (unsigned long long)b;
    if (ub > a) {
        r += 4;
    }
    if (b < 0LL || (unsigned long long)b < a) {
        r += 8;
    }
    hi = (unsigned int)(a >> 32);
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, ub);
    OBSERVE(2, hi);
}
/* PROG-END id=46 */
static void call_46(const arg_t *a) { prog_46(a[0].u, a[1].i); }
static const prog_desc_t desc_46 = {46, "br_ll_ull_cmp", call_46, 2, {PU("a", 0ULL, 18446744073709551615ULL), PS("b", (-9223372036854775807LL - 1), 9223372036854775807LL)}, 3, {{"r", K_INT}, {"ub", K_ULONG}, {"hi", K_UINT}}};

/* ========================================================================
   Group 3: integer and floating arithmetic, casts (programs 47 to 71)
   ======================================================================== */

/* Signed division and modulo, negative divisor, both operand signs. */
/* PROG-BEGIN id=47 name=ar_div_mod_neg_divisor */
/* IN x -50 50 */
/* IN y -7 -1 */
/* OBS q int */
/* OBS m int */
/* OBS chk int */
static void prog_47(int x, int y)
{
    int q;
    int m;
    int chk;
    q = x / y;
    m = x % y;
    chk = q * y + m;
    /* EPILOGUE */
    OBSERVE(0, q);
    OBSERVE(1, m);
    OBSERVE(2, chk);
}
/* PROG-END id=47 */
static void call_47(const arg_t *a) { prog_47((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_47 = {47, "ar_div_mod_neg_divisor", call_47, 2, {PS("x", -50, 50), PS("y", -7, -1)}, 3, {{"q", K_INT}, {"m", K_INT}, {"chk", K_INT}}};

/* Signed division and modulo, positive divisor and a negative constant
   divisor. */
/* PROG-BEGIN id=48 name=ar_div_mod_pos_divisor */
/* IN x -50 50 */
/* IN y 1 9 */
/* OBS q int */
/* OBS m int */
/* OBS c int */
/* OBS d int */
static void prog_48(int x, int y)
{
    int q;
    int m;
    int c;
    int d;
    q = x / y;
    m = x % y;
    c = x / -3;
    d = x % -3;
    /* EPILOGUE */
    OBSERVE(0, q);
    OBSERVE(1, m);
    OBSERVE(2, c);
    OBSERVE(3, d);
}
/* PROG-END id=48 */
static void call_48(const arg_t *a) { prog_48((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_48 = {48, "ar_div_mod_pos_divisor", call_48, 2, {PS("x", -50, 50), PS("y", 1, 9)}, 4, {{"q", K_INT}, {"m", K_INT}, {"c", K_INT}, {"d", K_INT}}};

/* x = x / y with y in a range excluding 0, then compound division and
   modulo. */
/* PROG-BEGIN id=49 name=ar_div_assign */
/* IN x -1000 1000 */
/* IN y 3 17 */
/* OBS v int */
/* OBS w int */
/* OBS u int */
static void prog_49(int x, int y)
{
    int v = x;
    int w;
    int u = x;
    v = v / y;
    w = v;
    v /= 2;
    u %= y;
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, w);
    OBSERVE(2, u);
}
/* PROG-END id=49 */
static void call_49(const arg_t *a) { prog_49((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_49 = {49, "ar_div_assign", call_49, 2, {PS("x", -1000, 1000), PS("y", 3, 17)}, 3, {{"v", K_INT}, {"w", K_INT}, {"u", K_INT}}};

/* Unsigned division and modulo over the full range; a negative int divided
   by an unsigned int is converted to unsigned int first. */
/* PROG-BEGIN id=50 name=ar_div_unsigned */
/* IN a 0 4294967295 */
/* IN b 1 4294967295 */
/* OBS q uint */
/* OBS m uint */
/* OBS qq uint */
static void prog_50(unsigned int a, unsigned int b)
{
    unsigned int q;
    unsigned int m;
    int n = -7;
    unsigned int qq;
    q = a / b;
    m = a % b;
    qq = n / b;
    /* EPILOGUE */
    OBSERVE(0, q);
    OBSERVE(1, m);
    OBSERVE(2, qq);
}
/* PROG-END id=50 */
static void call_50(const arg_t *a) { prog_50((unsigned int)a[0].u, (unsigned int)a[1].u); }
static const prog_desc_t desc_50 = {50, "ar_div_unsigned", call_50, 2, {PU("a", 0ULL, 4294967295ULL), PU("b", 1ULL, 4294967295ULL)}, 3, {{"q", K_UINT}, {"m", K_UINT}, {"qq", K_UINT}}};

/* Division of values next to the minimum int by small positive divisors. */
/* PROG-BEGIN id=51 name=ar_div_int_min */
/* IN x -2147483648 -2147483640 */
/* IN y 2 5 */
/* OBS q int */
/* OBS m int */
/* OBS o int */
/* OBS h int */
static void prog_51(int x, int y)
{
    int q;
    int m;
    int o;
    int h;
    q = x / y;
    m = x % y;
    o = x / 1;
    h = -(x + 1);
    /* EPILOGUE */
    OBSERVE(0, q);
    OBSERVE(1, m);
    OBSERVE(2, o);
    OBSERVE(3, h);
}
/* PROG-END id=51 */
static void call_51(const arg_t *a) { prog_51((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_51 = {51, "ar_div_int_min", call_51, 2, {PS("x", (-2147483647 - 1), -2147483640), PS("y", 2, 5)}, 4, {{"q", K_INT}, {"m", K_INT}, {"o", K_INT}, {"h", K_INT}}};

/* Shifts of non-negative int values (result below 2^31) and of unsigned
   int values (wrapping). */
/* PROG-BEGIN id=52 name=ar_shifts_int */
/* IN x 0 65535 */
/* IN s 0 15 */
/* OBS l int */
/* OBS r int */
/* OBS ul uint */
/* OBS ur uint */
static void prog_52(int x, int s)
{
    int l;
    int r;
    unsigned int ul;
    unsigned int ur;
    l = x << s;
    r = x >> s;
    ul = (unsigned int)x << (s + 16);
    ur = 0xF0000000U >> s;
    /* EPILOGUE */
    OBSERVE(0, l);
    OBSERVE(1, r);
    OBSERVE(2, ul);
    OBSERVE(3, ur);
}
/* PROG-END id=52 */
static void call_52(const arg_t *a) { prog_52((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_52 = {52, "ar_shifts_int", call_52, 2, {PS("x", 0, 65535), PS("s", 0, 15)}, 4, {{"l", K_INT}, {"r", K_INT}, {"ul", K_UINT}, {"ur", K_UINT}}};

/* 64-bit unsigned shifts by 0 to 63. */
/* PROG-BEGIN id=53 name=ar_shifts_ull */
/* IN v 0 18446744073709551615 */
/* IN s 0 63 */
/* OBS a ulong */
/* OBS b ulong */
/* OBS c ulong */
static void prog_53(unsigned long long v, int s)
{
    unsigned long long a;
    unsigned long long b;
    unsigned long long c;
    a = v << s;
    b = v >> s;
    c = (1ULL << s) - 1ULL;
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
    OBSERVE(2, c);
}
/* PROG-END id=53 */
static void call_53(const arg_t *a) { prog_53(a[0].u, (int)a[1].i); }
static const prog_desc_t desc_53 = {53, "ar_shifts_ull", call_53, 2, {PU("v", 0ULL, 18446744073709551615ULL), PS("s", 0, 63)}, 3, {{"a", K_ULONG}, {"b", K_ULONG}, {"c", K_ULONG}}};

/* Bitwise operators on signed int operands (two's complement). */
/* PROG-BEGIN id=54 name=ar_bitwise_signed */
/* IN x -1000 1000 */
/* IN m 0 255 */
/* OBS a int */
/* OBS b int */
/* OBS c int */
/* OBS d int */
/* OBS e uint */
static void prog_54(int x, int m)
{
    int a;
    int b;
    int c;
    int d;
    unsigned int e;
    a = x & 0xFF;
    b = x | m;
    c = x ^ m;
    d = ~x;
    e = (unsigned int)x & 0xF0F0U;
    /* EPILOGUE */
    OBSERVE(0, a);
    OBSERVE(1, b);
    OBSERVE(2, c);
    OBSERVE(3, d);
    OBSERVE(4, e);
}
/* PROG-END id=54 */
static void call_54(const arg_t *a) { prog_54((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_54 = {54, "ar_bitwise_signed", call_54, 2, {PS("x", -1000, 1000), PS("m", 0, 255)}, 5, {{"a", K_INT}, {"b", K_INT}, {"c", K_INT}, {"d", K_INT}, {"e", K_UINT}}};

/* Unsigned bit tricks: population count loop and lowest set bit. */
/* PROG-BEGIN id=55 name=ar_bit_tricks */
/* IN u 0 4294967295 */
/* OBS c int */
/* OBS low uint */
static void prog_55(unsigned int u)
{
    unsigned int v = u;
    int c = 0;
    unsigned int low;
    while (v != 0U) {
        v &= v - 1U;
        c++;
    }
    low = u & (0U - u);
    /* EPILOGUE */
    OBSERVE(0, c);
    OBSERVE(1, low);
}
/* PROG-END id=55 */
static void call_55(const arg_t *a) { prog_55((unsigned int)a[0].u); }
static const prog_desc_t desc_55 = {55, "ar_bit_tricks", call_55, 1, {PU("u", 0ULL, 4294967295ULL)}, 2, {{"c", K_INT}, {"low", K_UINT}}};

/* Truncating casts of any int to the four narrower integer types. */
/* PROG-BEGIN id=56 name=ar_cast_truncate */
/* IN x -2147483648 2147483647 */
/* OBS sc int */
/* OBS uc uint */
/* OBS sh int */
/* OBS us uint */
static void prog_56(int x)
{
    signed char sc;
    unsigned char uc;
    short sh;
    unsigned short us;
    sc = (signed char)x;
    uc = (unsigned char)x;
    sh = (short)x;
    us = (unsigned short)x;
    /* EPILOGUE */
    OBSERVE(0, sc);
    OBSERVE(1, uc);
    OBSERVE(2, sh);
    OBSERVE(3, us);
}
/* PROG-END id=56 */
static void call_56(const arg_t *a) { prog_56((int)a[0].i); }
static const prog_desc_t desc_56 = {56, "ar_cast_truncate", call_56, 1, {PS("x", (-2147483647 - 1), 2147483647)}, 4, {{"sc", K_INT}, {"uc", K_UINT}, {"sh", K_INT}, {"us", K_UINT}}};

/* Sign and zero extension from 8 and 16 bits to 32 and 64 bits. */
/* PROG-BEGIN id=57 name=ar_cast_extend */
/* IN c -128 127 */
/* IN b 0 255 */
/* IN h -32768 32767 */
/* OBS i int */
/* OBS u uint */
/* OBS ll long */
/* OBS ull ulong */
/* OBS ib int */
/* OBS uh uint */
/* OBS w uint */
/* OBS m long */
static void prog_57(signed char c, unsigned char b, short h)
{
    int i;
    unsigned int u;
    long long ll;
    unsigned long long ull;
    int ib;
    unsigned short uh;
    unsigned int w;
    long long m;
    i = c;
    u = (unsigned int)c;
    ll = c;
    ull = (unsigned long long)c;
    ib = b;
    uh = (unsigned short)h;
    w = (unsigned int)h;
    m = (long long)b - h;
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, u);
    OBSERVE(2, ll);
    OBSERVE(3, ull);
    OBSERVE(4, ib);
    OBSERVE(5, uh);
    OBSERVE(6, w);
    OBSERVE(7, m);
}
/* PROG-END id=57 */
static void call_57(const arg_t *a) { prog_57((signed char)a[0].i, (unsigned char)a[1].u, (short)a[2].i); }
static const prog_desc_t desc_57 = {57, "ar_cast_extend", call_57, 3, {PS("c", -128, 127), PU("b", 0ULL, 255ULL), PS("h", -32768, 32767)}, 8, {{"i", K_INT}, {"u", K_UINT}, {"ll", K_LONG}, {"ull", K_ULONG}, {"ib", K_INT}, {"uh", K_UINT}, {"w", K_UINT}, {"m", K_LONG}}};

/* long long narrowed to int, unsigned int and short; high word through an
   unsigned shift. */
/* PROG-BEGIN id=58 name=ar_cast_ll_narrow */
/* IN v -9223372036854775808 9223372036854775807 */
/* OBS i int */
/* OBS u uint */
/* OBS s int */
/* OBS hi uint */
static void prog_58(long long v)
{
    int i;
    unsigned int u;
    short s;
    unsigned int hi;
    i = (int)v;
    u = (unsigned int)v;
    s = (short)v;
    hi = (unsigned int)((unsigned long long)v >> 32);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, u);
    OBSERVE(2, s);
    OBSERVE(3, hi);
}
/* PROG-END id=58 */
static void call_58(const arg_t *a) { prog_58(a[0].i); }
static const prog_desc_t desc_58 = {58, "ar_cast_ll_narrow", call_58, 1, {PS("v", (-9223372036854775807LL - 1), 9223372036854775807LL)}, 4, {{"i", K_INT}, {"u", K_UINT}, {"s", K_INT}, {"hi", K_UINT}}};

/* unsigned int reinterpreted as signed types, then widened. */
/* PROG-BEGIN id=59 name=ar_cast_unsigned_to_signed */
/* IN u 0 4294967295 */
/* OBS i int */
/* OBS s int */
/* OBS sc int */
/* OBS ll long */
/* OBS ll2 long */
static void prog_59(unsigned int u)
{
    int i;
    short s;
    signed char sc;
    long long ll;
    long long ll2;
    i = (int)u;
    s = (short)u;
    sc = (signed char)u;
    ll = u;
    ll2 = (long long)(int)u;
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
    OBSERVE(2, sc);
    OBSERVE(3, ll);
    OBSERVE(4, ll2);
}
/* PROG-END id=59 */
static void call_59(const arg_t *a) { prog_59((unsigned int)a[0].u); }
static const prog_desc_t desc_59 = {59, "ar_cast_unsigned_to_signed", call_59, 1, {PU("u", 0ULL, 4294967295ULL)}, 5, {{"i", K_INT}, {"s", K_INT}, {"sc", K_INT}, {"ll", K_LONG}, {"ll2", K_LONG}}};

/* int to double (exact) and back; halving is exact, the conversion back
   truncates towards zero. */
/* PROG-BEGIN id=60 name=ar_int_double_roundtrip */
/* IN x -2147483648 2147483647 */
/* OBS d double */
/* OBS h double */
/* OBS back int */
/* OBS k int */
static void prog_60(int x)
{
    double d;
    double h;
    int back;
    int k;
    d = (double)x;
    h = d / 2.0;
    back = (int)d;
    k = (int)h;
    /* EPILOGUE */
    OBSERVE(0, d);
    OBSERVE(1, h);
    OBSERVE(2, back);
    OBSERVE(3, k);
}
/* PROG-END id=60 */
static void call_60(const arg_t *a) { prog_60((int)a[0].i); }
static const prog_desc_t desc_60 = {60, "ar_int_double_roundtrip", call_60, 1, {PS("x", (-2147483647 - 1), 2147483647)}, 4, {{"d", K_DOUBLE}, {"h", K_DOUBLE}, {"back", K_INT}, {"k", K_INT}}};

/* int rounded to float (to nearest even above 2^24); the float value always
   fits long long (at most 2^31 in magnitude); rounding error in double. */
/* PROG-BEGIN id=61 name=ar_int_to_float_round */
/* IN x -2147483648 2147483647 */
/* OBS f float */
/* OBS ll long */
/* OBS err double */
static void prog_61(int x)
{
    float f;
    long long ll;
    double err;
    f = (float)x;
    ll = (long long)f;
    err = (double)f - (double)x;
    /* EPILOGUE */
    OBSERVE(0, f);
    OBSERVE(1, ll);
    OBSERVE(2, err);
}
/* PROG-END id=61 */
static void call_61(const arg_t *a) { prog_61((int)a[0].i); }
static const prog_desc_t desc_61 = {61, "ar_int_to_float_round", call_61, 1, {PS("x", (-2147483647 - 1), 2147483647)}, 3, {{"f", K_FLOAT}, {"ll", K_LONG}, {"err", K_DOUBLE}}};

/* float rounding around 2^24 = 16777216, exhaustively: above it, adding
   1.0f may leave the value unchanged. */
/* PROG-BEGIN id=62 name=ar_float_ulp_boundary */
/* IN x 16777200 16777260 */
/* OBS f float */
/* OBS g float */
/* OBS r int */
static void prog_62(int x)
{
    float f;
    float g;
    int r;
    f = (float)x;
    g = f + 1.0f;
    if (f == g) {
        r = 1;
    } else {
        r = 0;
    }
    /* EPILOGUE */
    OBSERVE(0, f);
    OBSERVE(1, g);
    OBSERVE(2, r);
}
/* PROG-END id=62 */
static void call_62(const arg_t *a) { prog_62((int)a[0].i); }
static const prog_desc_t desc_62 = {62, "ar_float_ulp_boundary", call_62, 1, {PS("x", 16777200, 16777260)}, 3, {{"f", K_FLOAT}, {"g", K_FLOAT}, {"r", K_INT}}};

/* unsigned long long to double (rounded above 2^53) and back when the
   double is below 2^64. */
/* PROG-BEGIN id=63 name=ar_ull_double */
/* IN v 0 18446744073709551615 */
/* OBS d double */
/* OBS back ulong */
/* OBS ok int */
static void prog_63(unsigned long long v)
{
    double d;
    unsigned long long back;
    int ok;
    d = (double)v;
    if (d < 18446744073709551616.0) {
        back = (unsigned long long)d;
        ok = 1;
    } else {
        back = 0ULL;
        ok = 0;
    }
    /* EPILOGUE */
    OBSERVE(0, d);
    OBSERVE(1, back);
    OBSERVE(2, ok);
}
/* PROG-END id=63 */
static void call_63(const arg_t *a) { prog_63(a[0].u); }
static const prog_desc_t desc_63 = {63, "ar_ull_double", call_63, 1, {PU("v", 0ULL, 18446744073709551615ULL)}, 3, {{"d", K_DOUBLE}, {"back", K_ULONG}, {"ok", K_INT}}};

/* double division (exact by 8, rounded by 3) and truncation to int. */
/* PROG-BEGIN id=64 name=ar_double_div_trunc */
/* IN x -1000 1000 */
/* OBS h double */
/* OBS q double */
/* OBS t int */
/* OBS tq int */
static void prog_64(double x)
{
    double h;
    double q;
    int t;
    int tq;
    h = x / 8.0;
    q = x / 3.0;
    t = (int)h;
    tq = (int)q;
    /* EPILOGUE */
    OBSERVE(0, h);
    OBSERVE(1, q);
    OBSERVE(2, t);
    OBSERVE(3, tq);
}
/* PROG-END id=64 */
static void call_64(const arg_t *a) { prog_64(a[0].d); }
static const prog_desc_t desc_64 = {64, "ar_double_div_trunc", call_64, 1, {PF("x", -1000, 1000, 0)}, 4, {{"h", K_DOUBLE}, {"q", K_DOUBLE}, {"t", K_INT}, {"tq", K_INT}}};

/* Wrapping unsigned int arithmetic over the full range. */
/* PROG-BEGIN id=65 name=ar_unsigned_wrap */
/* IN a 0 4294967295 */
/* IN b 0 4294967295 */
/* OBS p uint */
/* OBS s uint */
/* OBS d uint */
/* OBS neg uint */
/* OBS wide ulong */
static void prog_65(unsigned int a, unsigned int b)
{
    unsigned int p;
    unsigned int s;
    unsigned int d;
    unsigned int neg;
    unsigned long long wide;
    p = a * b;
    s = a + b;
    d = a - b;
    neg = 0U - a;
    wide = (unsigned long long)a * b;
    /* EPILOGUE */
    OBSERVE(0, p);
    OBSERVE(1, s);
    OBSERVE(2, d);
    OBSERVE(3, neg);
    OBSERVE(4, wide);
}
/* PROG-END id=65 */
static void call_65(const arg_t *a) { prog_65((unsigned int)a[0].u, (unsigned int)a[1].u); }
static const prog_desc_t desc_65 = {65, "ar_unsigned_wrap", call_65, 2, {PU("a", 0ULL, 4294967295ULL), PU("b", 0ULL, 4294967295ULL)}, 5, {{"p", K_UINT}, {"s", K_UINT}, {"d", K_UINT}, {"neg", K_UINT}, {"wide", K_ULONG}}};

/* unsigned short operands promote to int: sums and differences do not
   wrap until narrowed; the product is computed in unsigned int. */
/* PROG-BEGIN id=66 name=ar_ushort_promotion */
/* IN a 0 65535 */
/* IN b 0 65535 */
/* OBS s int */
/* OBS us uint */
/* OBS p uint */
/* OBS d int */
/* OBS ud uint */
static void prog_66(unsigned short a, unsigned short b)
{
    int s;
    unsigned short us;
    unsigned int p;
    int d;
    unsigned short ud;
    s = a + b;
    us = (unsigned short)(a + b);
    p = (unsigned int)a * (unsigned int)b;
    d = a - b;
    ud = (unsigned short)(a - b);
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, us);
    OBSERVE(2, p);
    OBSERVE(3, d);
    OBSERVE(4, ud);
}
/* PROG-END id=66 */
static void call_66(const arg_t *a) { prog_66((unsigned short)a[0].u, (unsigned short)a[1].u); }
static const prog_desc_t desc_66 = {66, "ar_ushort_promotion", call_66, 2, {PU("a", 0ULL, 65535ULL), PU("b", 0ULL, 65535ULL)}, 5, {{"s", K_INT}, {"us", K_UINT}, {"p", K_UINT}, {"d", K_INT}, {"ud", K_UINT}}};

/* Every compound assignment operator and ++ / --, values kept small. */
/* PROG-BEGIN id=67 name=ar_compound_ops */
/* IN x 1 1000 */
/* IN y 1 31 */
/* OBS v int */
/* OBS w int */
static void prog_67(int x, int y)
{
    int v = x;
    int w;
    v += y;
    v *= 3;
    v -= 1;
    v /= 2;
    v %= 97;
    v <<= 2;
    v >>= 1;
    v |= 64;
    v &= 0x7F;
    v ^= y;
    v++;
    w = v;
    w--;
    w--;
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, w);
}
/* PROG-END id=67 */
static void call_67(const arg_t *a) { prog_67((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_67 = {67, "ar_compound_ops", call_67, 2, {PS("x", 1, 1000), PS("y", 1, 31)}, 2, {{"v", K_INT}, {"w", K_INT}}};

/* unsigned char operands promote to int: ~c is negative, shifts happen in
   int, results are narrowed back. */
/* PROG-BEGIN id=68 name=ar_uchar_promotion */
/* IN c 0 255 */
/* OBS inv uint */
/* OBS promoted int */
/* OBS sh uint */
/* OBS big int */
/* OBS rot uint */
static void prog_68(unsigned char c)
{
    unsigned char inv;
    int promoted;
    unsigned char sh;
    int big;
    unsigned char rot;
    inv = (unsigned char)~c;
    promoted = ~c;
    sh = (unsigned char)(c << 1);
    big = c << 20;
    rot = (unsigned char)((c << 3) | (c >> 5));
    /* EPILOGUE */
    OBSERVE(0, inv);
    OBSERVE(1, promoted);
    OBSERVE(2, sh);
    OBSERVE(3, big);
    OBSERVE(4, rot);
}
/* PROG-END id=68 */
static void call_68(const arg_t *a) { prog_68((unsigned char)a[0].u); }
static const prog_desc_t desc_68 = {68, "ar_uchar_promotion", call_68, 1, {PU("c", 0ULL, 255ULL)}, 5, {{"inv", K_UINT}, {"promoted", K_INT}, {"sh", K_UINT}, {"big", K_INT}, {"rot", K_UINT}}};

/* long long arithmetic beyond 32 bits, division guarded against zero. */
/* PROG-BEGIN id=69 name=ar_long_arith */
/* IN a -3000000000 3000000000 */
/* IN b -3 3 */
/* OBS p long */
/* OBS q long */
/* OBS r long */
/* OBS s long */
/* OBS t ulong */
static void prog_69(long long a, int b)
{
    long long p;
    long long q;
    long long r;
    long long s;
    unsigned long long t;
    p = a * b;
    if (b != 0) {
        q = a / b;
        r = a % b;
    } else {
        q = 0LL;
        r = 0LL;
    }
    s = a + 2147483648LL;
    t = (unsigned long long)a;
    /* EPILOGUE */
    OBSERVE(0, p);
    OBSERVE(1, q);
    OBSERVE(2, r);
    OBSERVE(3, s);
    OBSERVE(4, t);
}
/* PROG-END id=69 */
static void call_69(const arg_t *a) { prog_69(a[0].i, (int)a[1].i); }
static const prog_desc_t desc_69 = {69, "ar_long_arith", call_69, 2, {PS("a", -3000000000LL, 3000000000LL), PS("b", -3, 3)}, 5, {{"p", K_LONG}, {"q", K_LONG}, {"r", K_LONG}, {"s", K_LONG}, {"t", K_ULONG}}};

/* Rounded floating accumulation in a loop, in double and in float. */
/* PROG-BEGIN id=70 name=ar_float_accum */
/* IN n 0 20 */
/* OBS s double */
/* OBS m double */
/* OBS t float */
static void prog_70(int n)
{
    int i;
    double s = 0.0;
    double m;
    float t = 0.0f;
    for (i = 0; i < n; i++) {
        s = s + 0.1;
        t = t + 0.1f;
    }
    m = s * 3.0;
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, m);
    OBSERVE(2, t);
}
/* PROG-END id=70 */
static void call_70(const arg_t *a) { prog_70((int)a[0].i); }
static const prog_desc_t desc_70 = {70, "ar_float_accum", call_70, 1, {PS("n", 0, 20)}, 3, {{"s", K_DOUBLE}, {"m", K_DOUBLE}, {"t", K_FLOAT}}};

/* Wrapping signed arithmetic written through unsigned int: the conversion
   back to int is modular. */
/* PROG-BEGIN id=71 name=ar_wrap_via_unsigned */
/* IN x -2147483648 2147483647 */
/* IN y -2147483648 2147483647 */
/* OBS s int */
/* OBS p int */
static void prog_71(int x, int y)
{
    int s;
    int p;
    s = (int)((unsigned int)x + (unsigned int)y);
    p = (int)((unsigned int)x * (unsigned int)y);
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, p);
}
/* PROG-END id=71 */
static void call_71(const arg_t *a) { prog_71((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_71 = {71, "ar_wrap_via_unsigned", call_71, 2, {PS("x", (-2147483647 - 1), 2147483647), PS("y", (-2147483647 - 1), 2147483647)}, 2, {{"s", K_INT}, {"p", K_INT}}};

/* ========================================================================
   Group 4: memory (programs 72 to 92)
   ======================================================================== */

/* Array cells written and read with constant indices. */
/* PROG-BEGIN id=72 name=mem_array_const_index */
/* IN x -100 100 */
/* OBS r int */
/* OBS s int */
static void prog_72(int x)
{
    int a[4];
    int r;
    int s;
    a[0] = x;
    a[1] = a[0] + 1;
    a[2] = a[1] * 2;
    a[3] = a[0] - a[2];
    r = a[3];
    a[0] = a[3];
    s = a[0] + a[1];
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, s);
}
/* PROG-END id=72 */
static void call_72(const arg_t *a) { prog_72((int)a[0].i); }
static const prog_desc_t desc_72 = {72, "mem_array_const_index", call_72, 1, {PS("x", -100, 100)}, 2, {{"r", K_INT}, {"s", K_INT}}};

/* Array filled in a loop, then a prefix summed in a second loop. */
/* PROG-BEGIN id=73 name=mem_array_loop */
/* IN n 0 10 */
/* OBS s int */
/* OBS last int */
static void prog_73(int n)
{
    int a[10];
    int i;
    int s = 0;
    int last;
    for (i = 0; i < 10; i++) {
        a[i] = i * i;
    }
    for (i = 0; i < n; i++) {
        s += a[i];
    }
    last = a[9];
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, last);
}
/* PROG-END id=73 */
static void call_73(const arg_t *a) { prog_73((int)a[0].i); }
static const prog_desc_t desc_73 = {73, "mem_array_loop", call_73, 1, {PS("n", 0, 10)}, 2, {{"s", K_INT}, {"last", K_INT}}};

/* Writes at input-dependent indices (weak updates for an analyzer), the
   two indices coincide for no input and are symmetric. */
/* PROG-BEGIN id=74 name=mem_array_var_index */
/* IN i 0 7 */
/* IN v -50 50 */
/* OBS r int */
/* OBS t int */
/* OBS sum int */
static void prog_74(int i, int v)
{
    int a[8];
    int k;
    int r;
    int t;
    int sum = 0;
    for (k = 0; k < 8; k++) {
        a[k] = 1;
    }
    a[i] = v;
    a[7 - i] += 5;
    r = a[i];
    t = a[3];
    for (k = 0; k < 8; k++) {
        sum += a[k];
    }
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, t);
    OBSERVE(2, sum);
}
/* PROG-END id=74 */
static void call_74(const arg_t *a) { prog_74((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_74 = {74, "mem_array_var_index", call_74, 2, {PS("i", 0, 7), PS("v", -50, 50)}, 3, {{"r", K_INT}, {"t", K_INT}, {"sum", K_INT}}};

/* Partially initialized array: only the n initialized cells are read. */
/* PROG-BEGIN id=75 name=mem_array_partial_init */
/* IN n 1 8 */
/* OBS s int */
/* OBS m int */
static void prog_75(int n)
{
    int a[8];
    int i;
    int s;
    int m = 0;
    i = 0;
    do {
        a[i] = 10 + i;
        i++;
    } while (i < n);
    s = a[n - 1] + a[0];
    for (i = 0; i < n; i++) {
        m += a[i];
    }
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, m);
}
/* PROG-END id=75 */
static void call_75(const arg_t *a) { prog_75((int)a[0].i); }
static const prog_desc_t desc_75 = {75, "mem_array_partial_init", call_75, 1, {PS("n", 1, 8)}, 2, {{"s", K_INT}, {"m", K_INT}}};

/* Pointer arithmetic over an array: offset by an input, then a walk up to
   an end pointer. */
/* PROG-BEGIN id=76 name=mem_ptr_arith */
/* IN k 0 5 */
/* OBS v int */
/* OBS s int */
static void prog_76(int k)
{
    int a[6];
    int i;
    int *p;
    int *e;
    int v;
    int s = 0;
    for (i = 0; i < 6; i++) {
        a[i] = 3 * i;
    }
    p = &a[0];
    p = p + k;
    v = *p;
    p = &a[0];
    e = &a[5];
    while (p != e) {
        s += *p;
        p++;
    }
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, s);
}
/* PROG-END id=76 */
static void call_76(const arg_t *a) { prog_76((int)a[0].i); }
static const prog_desc_t desc_76 = {76, "mem_ptr_arith", call_76, 1, {PS("k", 0, 5)}, 2, {{"v", K_INT}, {"s", K_INT}}};

/* Writes through a walking pointer into an unsigned short array, then
   wrapping compound assignments through pointer + index. */
/* PROG-BEGIN id=77 name=mem_ptr_walk_write */
/* IN n 0 8 */
/* OBS s int */
/* OBS w uint */
/* OBS z uint */
static void prog_77(int n)
{
    unsigned short a[8];
    unsigned short *p;
    int i;
    int s;
    unsigned short w;
    unsigned short z;
    p = &a[0];
    for (i = 0; i < 8; i++) {
        *p = (unsigned short)(i * 9000);
        p++;
    }
    p = &a[0];
    for (i = 0; i < n; i++) {
        *(p + i) += 3000;
    }
    s = a[0] + a[7];
    w = a[3];
    z = a[7];
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, w);
    OBSERVE(2, z);
}
/* PROG-END id=77 */
static void call_77(const arg_t *a) { prog_77((int)a[0].i); }
static const prog_desc_t desc_77 = {77, "mem_ptr_walk_write", call_77, 1, {PS("n", 0, 8)}, 3, {{"s", K_INT}, {"w", K_UINT}, {"z", K_UINT}}};

/* Two pointers to the same local: writes through one are seen by name and
   through the other, and writes by name are seen through both. */
/* PROG-BEGIN id=78 name=mem_alias_two_ptrs */
/* IN x -9 9 */
/* IN y -9 9 */
/* OBS r1 int */
/* OBS r2 int */
/* OBS r3 int */
/* OBS r4 int */
static void prog_78(int x, int y)
{
    int v = x;
    int *p = &v;
    int *q = &v;
    int r1;
    int r2;
    int r3;
    int r4;
    *p = y + 1;
    r1 = v;
    v = v * 2;
    r2 = *q;
    *q += x;
    r3 = *p;
    r4 = v;
    /* EPILOGUE */
    OBSERVE(0, r1);
    OBSERVE(1, r2);
    OBSERVE(2, r3);
    OBSERVE(3, r4);
}
/* PROG-END id=78 */
static void call_78(const arg_t *a) { prog_78((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_78 = {78, "mem_alias_two_ptrs", call_78, 2, {PS("x", -9, 9), PS("y", -9, 9)}, 4, {{"r1", K_INT}, {"r2", K_INT}, {"r3", K_INT}, {"r4", K_INT}}};

/* Pointer selected by a condition, then written through. */
/* PROG-BEGIN id=79 name=mem_ptr_select */
/* IN c -2 2 */
/* IN x 0 10 */
/* IN y 0 10 */
/* OBS va int */
/* OBS vb int */
/* OBS r int */
static void prog_79(int c, int x, int y)
{
    int va = x;
    int vb = y;
    int *p;
    int r;
    if (c > 0) {
        p = &va;
    } else {
        p = &vb;
    }
    *p = 100;
    *p += c;
    r = *p;
    /* EPILOGUE */
    OBSERVE(0, va);
    OBSERVE(1, vb);
    OBSERVE(2, r);
}
/* PROG-END id=79 */
static void call_79(const arg_t *a) { prog_79((int)a[0].i, (int)a[1].i, (int)a[2].i); }
static const prog_desc_t desc_79 = {79, "mem_ptr_select", call_79, 3, {PS("c", -2, 2), PS("x", 0, 10), PS("y", 0, 10)}, 3, {{"va", K_INT}, {"vb", K_INT}, {"r", K_INT}}};

/* Pointer re-selected at every iteration; a last write goes through the
   pointer left by the loop. */
/* PROG-BEGIN id=80 name=mem_ptr_select_loop */
/* IN n 0 9 */
/* OBS even int */
/* OBS odd int */
static void prog_80(int n)
{
    int even = 0;
    int odd = 0;
    int *p = &even;
    int i;
    for (i = 0; i < n; i++) {
        if (i % 2 == 0) {
            p = &even;
        } else {
            p = &odd;
        }
        *p += i;
    }
    *p += 1000;
    /* EPILOGUE */
    OBSERVE(0, even);
    OBSERVE(1, odd);
}
/* PROG-END id=80 */
static void call_80(const arg_t *a) { prog_80((int)a[0].i); }
static const prog_desc_t desc_80 = {80, "mem_ptr_select_loop", call_80, 1, {PS("n", 0, 9)}, 2, {{"even", K_INT}, {"odd", K_INT}}};

/* Struct with fields of 8, 16, 32 and 64 bits. */
/* PROG-BEGIN id=81 name=mem_struct_fields */
/* IN x -70000 70000 */
/* OBS lc uint */
/* OBS ls int */
/* OBS li int */
/* OBS ll long */
/* OBS lu uint */
/* OBS r int */
static void prog_81(int x)
{
    struct mixed m;
    unsigned char lc;
    short ls;
    int li;
    long long ll;
    unsigned int lu;
    int r;
    m.c = (unsigned char)x;
    m.s = (short)x;
    m.i = x;
    m.l = (long long)x * 100000LL;
    m.u = (unsigned int)x;
    lc = m.c;
    ls = m.s;
    li = m.i;
    ll = m.l;
    lu = m.u;
    r = m.c + m.s;
    /* EPILOGUE */
    OBSERVE(0, lc);
    OBSERVE(1, ls);
    OBSERVE(2, li);
    OBSERVE(3, ll);
    OBSERVE(4, lu);
    OBSERVE(5, r);
}
/* PROG-END id=81 */
static void call_81(const arg_t *a) { prog_81((int)a[0].i); }
static const prog_desc_t desc_81 = {81, "mem_struct_fields", call_81, 1, {PS("x", -70000, 70000)}, 6, {{"lc", K_UINT}, {"ls", K_INT}, {"li", K_INT}, {"ll", K_LONG}, {"lu", K_UINT}, {"r", K_INT}}};

/* Pointer to a struct field and pointer to the struct. */
/* PROG-BEGIN id=82 name=mem_struct_field_ptr */
/* IN x -100 100 */
/* IN y -100 100 */
/* OBS fa int */
/* OBS fb int */
static void prog_82(int x, int y)
{
    struct pair pr;
    int *p;
    struct pair *ps;
    int fa;
    int fb;
    pr.a = x;
    pr.b = y;
    p = &pr.b;
    *p = *p + pr.a;
    ps = &pr;
    ps->a = ps->b * 2;
    fa = pr.a;
    fb = pr.b;
    /* EPILOGUE */
    OBSERVE(0, fa);
    OBSERVE(1, fb);
}
/* PROG-END id=82 */
static void call_82(const arg_t *a) { prog_82((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_82 = {82, "mem_struct_field_ptr", call_82, 2, {PS("x", -100, 100), PS("y", -100, 100)}, 2, {{"fa", K_INT}, {"fb", K_INT}}};

/* Array of structs with a short and an unsigned char field. */
/* PROG-BEGIN id=83 name=mem_struct_array */
/* IN n 0 5 */
/* IN k 0 4 */
/* OBS s int */
/* OBS v uint */
/* OBS w uint */
static void prog_83(int n, int k)
{
    struct cell cs[5];
    struct cell *pc;
    int i;
    int s = 0;
    unsigned char v;
    unsigned char w;
    for (i = 0; i < 5; i++) {
        cs[i].k = (short)(i * 100 - 200);
        cs[i].v = (unsigned char)(i * 60);
    }
    cs[k].k += n;
    pc = &cs[k];
    pc->v = (unsigned char)(pc->v + 200);
    for (i = 0; i < 5; i++) {
        s += cs[i].k;
    }
    v = cs[k].v;
    w = cs[4].v;
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, v);
    OBSERVE(2, w);
}
/* PROG-END id=83 */
static void call_83(const arg_t *a) { prog_83((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_83 = {83, "mem_struct_array", call_83, 2, {PS("n", 0, 5), PS("k", 0, 4)}, 3, {{"s", K_INT}, {"v", K_UINT}, {"w", K_UINT}}};

/* Bytes of an unsigned int read and written through unsigned char *. */
/* PROG-BEGIN id=84 name=mem_bytes_unsigned */
/* IN x 0 4294967295 */
/* ENDIAN little */
/* OBS b0 uint */
/* OBS b3 uint */
/* OBS r uint */
static void prog_84(unsigned int x)
{
    unsigned int v = x;
    unsigned char *p = (unsigned char *)&v;
    unsigned char b0;
    unsigned char b3;
    unsigned int r;
    b0 = p[0];
    b3 = p[3];
    p[1] = 0xAB;
    r = v;
    /* EPILOGUE */
    OBSERVE(0, b0);
    OBSERVE(1, b3);
    OBSERVE(2, r);
}
/* PROG-END id=84 */
static void call_84(const arg_t *a) { prog_84((unsigned int)a[0].u); }
static const prog_desc_t desc_84 = {84, "mem_bytes_unsigned", call_84, 1, {PU("x", 0ULL, 4294967295ULL)}, 3, {{"b0", K_UINT}, {"b3", K_UINT}, {"r", K_UINT}}};

/* Bytes of an int summed in a loop; clearing the top byte makes the value
   non-negative. */
/* PROG-BEGIN id=85 name=mem_bytes_int */
/* IN x -2147483648 2147483647 */
/* ENDIAN little */
/* OBS s int */
/* OBS r int */
static void prog_85(int x)
{
    int v = x;
    unsigned char *p = (unsigned char *)&v;
    int i;
    int s = 0;
    int r;
    for (i = 0; i < 4; i++) {
        s += p[i];
    }
    p[3] = 0;
    r = v;
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, r);
}
/* PROG-END id=85 */
static void call_85(const arg_t *a) { prog_85((int)a[0].i); }
static const prog_desc_t desc_85 = {85, "mem_bytes_int", call_85, 1, {PS("x", (-2147483647 - 1), 2147483647)}, 2, {{"s", K_INT}, {"r", K_INT}}};

/* In-place reversal of an array prefix with two indices. */
/* PROG-BEGIN id=86 name=mem_array_reverse */
/* IN n 0 8 */
/* OBS a0 int */
/* OBS a7 int */
/* OBS i int */
/* OBS j int */
static void prog_86(int n)
{
    int a[8];
    int i;
    int j;
    int t;
    int a0;
    int a7;
    for (i = 0; i < 8; i++) {
        a[i] = i + 1;
    }
    i = 0;
    j = n - 1;
    while (i < j) {
        t = a[i];
        a[i] = a[j];
        a[j] = t;
        i++;
        j--;
    }
    a0 = a[0];
    a7 = a[7];
    /* EPILOGUE */
    OBSERVE(0, a0);
    OBSERVE(1, a7);
    OBSERVE(2, i);
    OBSERVE(3, j);
}
/* PROG-END id=86 */
static void call_86(const arg_t *a) { prog_86((int)a[0].i); }
static const prog_desc_t desc_86 = {86, "mem_array_reverse", call_86, 1, {PS("n", 0, 8)}, 4, {{"a0", K_INT}, {"a7", K_INT}, {"i", K_INT}, {"j", K_INT}}};

/* Two pointers into the same array compared with <, moving towards each
   other. */
/* PROG-BEGIN id=87 name=mem_ptr_compare */
/* IN lo 0 7 */
/* IN hi 0 7 */
/* OBS c int */
/* OBS s int */
static void prog_87(int lo, int hi)
{
    int a[8];
    int i;
    int *p;
    int *q;
    int c = 0;
    int s = 0;
    for (i = 0; i < 8; i++) {
        a[i] = i * i;
    }
    p = &a[lo];
    q = &a[hi];
    while (p < q) {
        s += *q - *p;
        c++;
        p++;
        q--;
    }
    /* EPILOGUE */
    OBSERVE(0, c);
    OBSERVE(1, s);
}
/* PROG-END id=87 */
static void call_87(const arg_t *a) { prog_87((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_87 = {87, "mem_ptr_compare", call_87, 2, {PS("lo", 0, 7), PS("hi", 0, 7)}, 2, {{"c", K_INT}, {"s", K_INT}}};

/* Histogram of decimal digits in an unsigned char array indexed by a
   computed value. */
/* PROG-BEGIN id=88 name=mem_histogram */
/* IN x 0 99999 */
/* OBS h0 uint */
/* OBS h9 uint */
/* OBS mx int */
static void prog_88(int x)
{
    unsigned char h[10];
    int v = x;
    int i;
    unsigned char h0;
    unsigned char h9;
    int mx = 0;
    for (i = 0; i < 10; i++) {
        h[i] = 0;
    }
    do {
        h[v % 10]++;
        v /= 10;
    } while (v != 0);
    for (i = 0; i < 10; i++) {
        if (h[i] > mx) {
            mx = h[i];
        }
    }
    h0 = h[0];
    h9 = h[9];
    /* EPILOGUE */
    OBSERVE(0, h0);
    OBSERVE(1, h9);
    OBSERVE(2, mx);
}
/* PROG-END id=88 */
static void call_88(const arg_t *a) { prog_88((int)a[0].i); }
static const prog_desc_t desc_88 = {88, "mem_histogram", call_88, 1, {PS("x", 0, 99999)}, 3, {{"h0", K_UINT}, {"h9", K_UINT}, {"mx", K_INT}}};

/* 64-bit arrays: unsigned cells wrapping past 2^64, signed cells beyond 32
   bits. */
/* PROG-BEGIN id=89 name=mem_array_64bit */
/* IN n 0 3 */
/* OBS r ulong */
/* OBS t long */
static void prog_89(int n)
{
    unsigned long long a[4];
    long long b[2];
    int i;
    unsigned long long r;
    long long t;
    a[0] = 0xFFFFFFFFFFFFFFF0ULL;
    for (i = 1; i < 4; i++) {
        a[i] = a[i - 1] + 9ULL;
    }
    r = a[n];
    b[0] = -5LL - n;
    b[1] = b[0] * 4000000000LL;
    t = b[1];
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, t);
}
/* PROG-END id=89 */
static void call_89(const arg_t *a) { prog_89((int)a[0].i); }
static const prog_desc_t desc_89 = {89, "mem_array_64bit", call_89, 1, {PS("n", 0, 3)}, 2, {{"r", K_ULONG}, {"t", K_LONG}}};

/* Two pointers into the same array that alias exactly when i == j. */
/* PROG-BEGIN id=90 name=mem_alias_array_ptrs */
/* IN i 0 4 */
/* IN j 0 4 */
/* OBS r int */
/* OBS s int */
/* OBS sum int */
static void prog_90(int i, int j)
{
    int a[5];
    int k;
    int *p;
    int *q;
    int r;
    int s;
    int sum = 0;
    for (k = 0; k < 5; k++) {
        a[k] = 0;
    }
    p = &a[i];
    q = &a[j];
    *p = 1;
    *q = 2;
    r = *p;
    a[i] += 10;
    s = *q;
    for (k = 0; k < 5; k++) {
        sum += a[k];
    }
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, s);
    OBSERVE(2, sum);
}
/* PROG-END id=90 */
static void call_90(const arg_t *a) { prog_90((int)a[0].i, (int)a[1].i); }
static const prog_desc_t desc_90 = {90, "mem_alias_array_ptrs", call_90, 2, {PS("i", 0, 4), PS("j", 0, 4)}, 3, {{"r", K_INT}, {"s", K_INT}, {"sum", K_INT}}};

/* Bytes of a short read through unsigned char *; clearing the low byte. */
/* PROG-BEGIN id=91 name=mem_bytes_short */
/* IN x -32768 32767 */
/* ENDIAN little */
/* OBS lo uint */
/* OBS hi uint */
/* OBS r int */
static void prog_91(short x)
{
    short v = x;
    unsigned char *p = (unsigned char *)&v;
    unsigned char lo;
    unsigned char hi;
    short r;
    lo = p[0];
    hi = p[1];
    p[0] = 0;
    r = v;
    /* EPILOGUE */
    OBSERVE(0, lo);
    OBSERVE(1, hi);
    OBSERVE(2, r);
}
/* PROG-END id=91 */
static void call_91(const arg_t *a) { prog_91((short)a[0].i); }
static const prog_desc_t desc_91 = {91, "mem_bytes_short", call_91, 1, {PS("x", -32768, 32767)}, 3, {{"lo", K_UINT}, {"hi", K_UINT}, {"r", K_INT}}};

/* Struct pointer walking an array of structs; it may end one past the last
   element, where it is not dereferenced. */
/* PROG-BEGIN id=92 name=mem_struct_ptr_walk */
/* IN n 0 4 */
/* OBS s int */
/* OBS t int */
static void prog_92(int n)
{
    struct pair ps[4];
    struct pair *p;
    int i;
    int s;
    int t;
    for (i = 0; i < 4; i++) {
        ps[i].a = i;
        ps[i].b = 10 * i;
    }
    p = &ps[0];
    for (i = 0; i < n; i++) {
        p->a += p->b;
        p++;
    }
    s = ps[0].a + ps[3].a;
    t = ps[1].a * 100 + ps[2].a;
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, t);
}
/* PROG-END id=92 */
static void call_92(const arg_t *a) { prog_92((int)a[0].i); }
static const prog_desc_t desc_92 = {92, "mem_struct_ptr_walk", call_92, 1, {PS("n", 0, 4)}, 2, {{"s", K_INT}, {"t", K_INT}}};

/* ========================================================================
   Driver (the only part that uses the C library)
   ======================================================================== */

#include <stdio.h>
#include <string.h>

#define MAXC 320          /* candidates per parameter */
#define TUPLE_CAP 1000UL  /* largest cartesian product enumerated in full */
#define RANDOM_TUPLES 300 /* tuples drawn when the product is larger */

static const prog_desc_t *const all_progs[] = {
    &desc_1,  &desc_2,  &desc_3,  &desc_4,  &desc_5,  &desc_6,  &desc_7,
    &desc_8,  &desc_9,  &desc_10, &desc_11, &desc_12, &desc_13, &desc_14,
    &desc_15, &desc_16, &desc_17, &desc_18, &desc_19, &desc_20, &desc_21,
    &desc_22, &desc_23, &desc_24, &desc_25, &desc_26, &desc_27, &desc_28,
    &desc_29, &desc_30, &desc_31, &desc_32, &desc_33, &desc_34, &desc_35,
    &desc_36, &desc_37, &desc_38, &desc_39, &desc_40, &desc_41, &desc_42,
    &desc_43, &desc_44, &desc_45, &desc_46, &desc_47, &desc_48, &desc_49,
    &desc_50, &desc_51, &desc_52, &desc_53, &desc_54, &desc_55, &desc_56,
    &desc_57, &desc_58, &desc_59, &desc_60, &desc_61, &desc_62, &desc_63,
    &desc_64, &desc_65, &desc_66, &desc_67, &desc_68, &desc_69, &desc_70,
    &desc_71, &desc_72, &desc_73, &desc_74, &desc_75, &desc_76, &desc_77,
    &desc_78, &desc_79, &desc_80, &desc_81, &desc_82, &desc_83, &desc_84,
    &desc_85, &desc_86, &desc_87, &desc_88, &desc_89, &desc_90, &desc_91,
    &desc_92
};

static int g_fail = 0;
static unsigned long long lcg_state = 1ULL;

static unsigned long long lcg32(void)
{
    lcg_state = lcg_state * 6364136223846793005ULL + 1442695040888963407ULL;
    return lcg_state >> 32;
}

static unsigned long long rnd64(void)
{
    unsigned long long h = lcg32();
    unsigned long long l = lcg32();
    return (h << 32) | l;
}

static long long to_ll(unsigned long long u)
{
    long long r;
    memcpy(&r, &u, sizeof r);
    return r;
}

static double double_of_bits(unsigned long long u)
{
    double d;
    memcpy(&d, &u, sizeof d);
    return d;
}

/* Bit pattern of d, every NaN mapped to the canonical quiet NaN. */
static unsigned long long bits_of_double(double d)
{
    unsigned long long u;
    if (d != d) {
        return 0x7ff8000000000000ULL;
    }
    memcpy(&u, &d, sizeof u);
    return u;
}

static arg_t cand[MAXP][MAXC];
static int ncand[MAXP];
static int hi_index[MAXP];

static arg_t make_arg(const param_desc_t *p, unsigned long long bits)
{
    arg_t a;
    a.u = bits;
    a.i = to_ll(bits);
    a.d = 0.0;
    a.special = 0;
    if (p->kind == P_F) {
        a.d = (double)a.i;
    }
    return a;
}

/* Adds the value with two's complement pattern bits unless already there. */
static void add_cand(const param_desc_t *p, int k, unsigned long long bits)
{
    int j;
    if (ncand[k] >= MAXC - 8) {
        return;
    }
    for (j = 0; j < ncand[k]; j++) {
        if (cand[k][j].u == bits) {
            return;
        }
    }
    cand[k][ncand[k]] = make_arg(p, bits);
    ncand[k]++;
}

/* One sample of [lo, lo + span] (arithmetic modulo 2^64, valid for signed
   and unsigned ranges alike). mode 0: uniform; mode 1: small magnitude of
   either sign; mode 2: neighbour of a power of two, of either sign. */
static unsigned long long pick_value(unsigned long long lo, unsigned long long span, int mode)
{
    unsigned long long r = rnd64();
    unsigned long long w;
    if (mode == 1) {
        w = rnd64();
        w = w >> (r % 64ULL);
        if (((r >> 8) & 1ULL) != 0ULL) {
            w = 0ULL - w;
        }
        if (w - lo <= span) {
            return w;
        }
    } else if (mode == 2) {
        w = (1ULL << (r % 64ULL)) + ((r >> 8) % 3ULL) - 1ULL;
        if (((r >> 16) & 1ULL) != 0ULL) {
            w = 0ULL - w;
        }
        if (w - lo <= span) {
            return w;
        }
    }
    r = rnd64();
    if (span == ~0ULL) {
        return r;
    }
    return lo + r % (span + 1ULL);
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
            add_cand(p, k, lo + v);
        }
        hi_index[k] = ncand[k] - 1;
    } else {
        add_cand(p, k, lo);
        add_cand(p, k, lo + 1ULL);
        add_cand(p, k, p->hi - 1ULL);
        add_cand(p, k, p->hi);
        hi_index[k] = ncand[k] - 1;
        if (~0ULL - lo <= span) {
            add_cand(p, k, ~0ULL);
        }
        if (0ULL - lo <= span) {
            add_cand(p, k, 0ULL);
        }
        if (1ULL - lo <= span) {
            add_cand(p, k, 1ULL);
        }
        for (s = 0; s < nsamples; s++) {
            add_cand(p, k, pick_value(lo, span, s % 3));
        }
    }
    if (p->kind == P_F && p->specials != 0) {
        static const unsigned long long sp[5] = {
            0x0000000000000000ULL, 0x8000000000000000ULL, 0x7ff0000000000000ULL,
            0xfff0000000000000ULL, 0x7ff8000000000000ULL
        };
        for (s = 0; s < 5; s++) {
            arg_t a;
            a.i = 0LL;
            a.u = 0ULL;
            a.d = double_of_bits(sp[s]);
            a.special = 1;
            cand[k][ncand[k]] = a;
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
        unsigned long long span = pd->params[k].hi - pd->params[k].lo;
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
