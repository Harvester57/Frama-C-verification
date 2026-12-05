/* Real C99 ground-truth oracle for Gauges_core verification.

   Purpose
   -------
   This file holds small, strictly UB-free C99 loop programs for the "gauges"
   abstract domain of Frama-C Eva (affine relations between local variables
   and loop counters), and a driver that runs each of them on concrete inputs
   taken from declared input ranges. For every concrete run it prints the
   value of the snapshotted locals each time a snapshot point is executed
   (inside or outside loops) and the final value of every observed local. A
   differential probe analyzes the same program text with the verified
   Gauges_core and with live Frama-C (-eva -eva-domains gauges), starting
   from the declared input ranges, and checks that every value printed here
   lies in the abstract value inferred at the same program point.

   This is the contract of section 1.4 of docs/PLAN_GAUGES_VERIFIED.md. The
   places where that section left a choice, and the one place where it had
   to be extended, are listed under "Readings chosen" below.

   Build contract: gcc and clang, -std=c99 -O2 / -O0 -Wall -Wextra -Werror;
   the four binaries print byte-identical output. No arguments, no input, no
   environment dependence, no pointer value printed (only byte offsets).
   <stdint.h> is included first, for the fixed-width type names used by the
   bodies; <stdio.h> and <string.h> are included only by the driver, after
   the last program.

   Program grammar (everything a probe needs is between the two markers)
   ---------------------------------------------------------------------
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
   (the comment delimiters are written with a space here only because this is
   itself a comment; in the file they are ordinary comments, each alone on
   its line, starting in column 1 for the PROG-BEGIN, IN, OBS and PROG-END
   lines and indented by four spaces for the EPILOGUE line. The function
   header is on one line, the opening brace alone on the next line.)

   - Ids are consecutive from 1. Every program has at least one parameter
     and at least one observed local.
   - IN: <lo> and <hi> are decimal integers, the inclusive range of the
     parameter. Every value of the range is representable in the parameter
     type. Parameters have a fixed-width integer type; they are never
     assigned, never observed, and their address is never taken.
   - OBS: <name> is a local variable of the function (never a parameter,
     never an array). <kind> is one of
       int          int8_t, int16_t or int32_t
       uint         uint8_t, uint16_t or uint32_t
       long         int64_t
       ulong        uint64_t
       ofs <array>  a pointer; it always points into, or one past the end
                    of, the local array <array>, and is observed as its
                    signed byte offset from the start of that array (so an
                    offset is a multiple of the element size, between 0 and
                    the size of the array in bytes, both included)
   - Everything between the opening brace of the function and the EPILOGUE
     comment is the analyzable body. The function has a single exit, at its
     end: bodies contain no return statement.
   - SNAP(<point>, <name>); stands alone on its line, anywhere a statement
     may stand in the body. <point> is a decimal id, unique in the program
     (points count from 1 in textual order); <name> is one of the observed
     locals of the program. Each execution records the value the local has
     at that point. A snapshot point that is never reached on some run
     simply produces no record for that run.
   - The lines after the EPILOGUE comment belong to the driver.
     OBSERVE(k, <name>) names exactly the local of the k-th OBS line (slots
     count from 0) and records its final value, the value it has where the
     EPILOGUE comment stands. For a slot of kind "ofs <array>" the OBSERVE
     line is followed by one more driver line, OBSERVE_BASE(k, <array>);
     (see "Readings chosen").
   - The lines call_<n> and desc_<n> that follow each PROG-END belong to the
     driver (typed call thunk, and the table row repeating the IN and OBS
     lines).

   The macros are plain assignments to file-scope objects, without any call
   and without the & operator, so that a probe may also analyze a whole
   function with the macros in place: they never make a local address-taken.
   SNAP and OBSERVE convert the local to unsigned long long (for a pointer
   this is its address, which the driver only uses to compute the offset
   after the function has returned; a probe will normally replace SNAP by
   its own instrumentation and cut the function at the EPILOGUE comment).

   Analyzable subset used by the bodies
   ------------------------------------
   - Locals only: no global is read or written by a body.
   - Types: int8_t, uint8_t, int16_t, uint16_t, int32_t, uint32_t, int64_t,
     uint64_t; one-dimensional arrays of these with a constant size;
     pointers to these integer types. Never char, short, int, long, no
     floating point, no struct, no union, no bitfield, no VLA.
   - Declarations come first in the body, one variable per declaration, and
     every one has an initializer: "T x = e;", "T *p = e;" and, for arrays,
     "T a[N] = {0};" (every element zero; the only initializer list used).
   - Statements: expression statements that are an assignment "lv = e", a
     compound assignment "lv op= e" (+= -= *= /= %= &= |= ^= <<= >>=) or
     "lv++" / "lv--"; if / else (also "else if"); while; do-while; for
     (init and step are each one such statement, the condition one
     expression; "while (1)" is used for loops left by break); break;
     continue; SNAP lines. Every branch and loop body is a braced block.
     Loops are nested up to depth 3. No function call, no switch, no goto,
     no return, no comma operator, no conditional operator, no sizeof.
   - Expressions (no side effect inside an expression): integer constants in
     decimal or hexadecimal with the suffixes U, LL, ULL; variables;
     + - * / %; unary -; & | ^ << >>; < <= > >= == !=; && || (short
     circuit); casts between the integer types above; a[e]; *p; &x; &a[e];
     an array name used as a pointer to its first element; pointer +
     integer and pointer - integer; p++ / p-- / p += e / p -= e as
     statements; == != < between pointers into the same array. The minimum
     int32_t is written (-2147483647 - 1), the minimum int64_t
     (-9223372036854775807LL - 1).

   Behaviour the results depend on
   -------------------------------
   No program has undefined or unspecified behaviour on any input of its
   declared ranges: no signed overflow (after the integer promotions: the
   narrow unsigned types are cast to uint32_t before a multiplication that
   could exceed INT_MAX), no division or modulo by zero, every shift amount
   within [0, width) of the promoted left operand and no shift of a negative
   value, no out-of-bounds access, no read of an uninitialized object, no
   pointer formed outside [array, array + length], no dereference of a
   one-past-the-end pointer, no object both modified and read for another
   purpose than computing its new value between two sequence points (in
   "a[a[0]] = e" the index element a[0] is never the element written).
   Every loop terminates on every input. The
   results do depend on these implementation properties, common to gcc and
   clang on x86_64:
   - two's complement; int is 32 bits (integer promotions of the 8 and 16
     bit types go to a 32-bit int), long long is 64 bits;
   - conversion of an out-of-range value to a signed integer type is modular
     (C99 6.3.1.3p3 makes it implementation-defined; used on purpose, it is
     a test target), both for explicit casts and for the implicit conversion
     of an assignment or compound assignment to an 8 or 16 bit variable;
   - unsigned arithmetic wraps (fully defined by the standard; also a test
     target: several programs wrap for some or all of their inputs).

   Output format
   -------------
   One line per execution of a snapshot point:
     S <id> <point> <in0> ... <ink> | <name>=<hex>
   and one line per concrete run:
     R <id> <in0> ... <ink> | <name0>=<hex0> ... <namem>=<hexm>
   - <ini>: the value passed for the i-th parameter, in decimal.
   - <hex>: exactly 16 lowercase hexadecimal digits. Kinds int, long: the
     value sign-extended to 64 bits (two's complement pattern). Kinds uint,
     ulong: the value zero-extended to 64 bits. Kind ofs: the signed byte
     offset from the start of the named array, sign-extended to 64 bits (it
     is never negative in this corpus).
   - The S lines of a run are printed in execution order, immediately before
     the R line of that run: the S lines found between two R lines of a
     program all belong to the run of the second one (they repeat its
     inputs). A run that reaches no snapshot point prints only its R line.
   The last line is "TOTAL <records>", the number of S and R lines.

   Readings chosen where section 1.4 left a choice (or had to be extended)
   -----------------------------------------------------------------------
   1. Extension: OBSERVE_BASE. SNAP(<point>, <name>) and OBSERVE(<k>, <name>)
      do not see the array an "ofs" local is measured against, and C99 has
      no way to recover it from the pointer. The epilogue (driver-owned by
      section 1.4) therefore has, right after the OBSERVE line of each "ofs"
      slot k, the line OBSERVE_BASE(k, <array>); which records the start and
      the byte size of the array. No extra line appears in the analyzable
      body. A consequence is the ordering rule above: snapshot records are
      buffered during the run and printed, with their offsets resolved, just
      before the R line.
   2. Kinds int / uint are the types of at most 32 bits, long / ulong the 64
      bit types ("the value, 32 or 64 bits"); every value is printed on 64
      bits as described above, whatever the width of the type.
   3. Arrays are initialized at their declaration with {0}.
   4. "Locals only" is read as: a body never reads or writes a global; the
      parameters are read-only inputs.
   5. "else if" chains are used and count as if / else.
   6. Bodies may use the address-of operator on a local scalar or an array
      element (&x, &a[e]) and dereference the resulting pointer: this is
      needed to exercise the paths where the domain must not track, or must
      forget, a variable. An observed local may be such an address-taken
      variable.

   Input enumeration (deterministic: no time, no addresses, no rand())
   -------------------------------------------------------------------
   When every parameter range has at most 256 values and the product of the
   range sizes is at most TUPLE_CAP, the program is run on every input tuple
   of its declared ranges (this is the case of all programs but the few
   with a wide range). Otherwise each parameter gets a candidate list: the
   whole range when it is small (at most 256 values for a single parameter,
   12 with two parameters, 6 with more), otherwise lo, lo+1, hi-1, hi, and
   -1, 0, 1 when in range, plus samples drawn from a fixed-seed 64-bit LCG
   (uniform, small magnitudes, and neighbours of powers of two). The runs
   are the full cartesian product of the candidate lists when it has at
   most TUPLE_CAP tuples, otherwise the tuples made of lo/hi corners
   followed by RANDOM_TUPLES tuples drawn from the candidate lists.

   Self-checks (any violation is reported on stderr and makes the exit
   status 2): every program stores exactly its declared observation slots;
   every recorded value fits its declared kind; every "ofs" value, at every
   S and R record, lies in [0, size of the array]; every SNAP names an
   observed local of the running program; the snapshot buffer never
   overflows (no record is ever dropped). */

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

/* For every integer type the conversion to unsigned long long yields the
   64-bit two's complement pattern of the (sign- or zero-extended) value.
   For a pointer it yields its address, used only to compute an offset. */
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
    long long i;          /* value of a signed parameter */
    unsigned long long u; /* value of an unsigned parameter */
} arg_t;

enum { P_S, P_U };
enum { K_INT, K_UINT, K_LONG, K_ULONG, K_OFS };

typedef struct {
    const char *name;
    int kind;
    unsigned long long lo; /* two's complement pattern of the bound */
    unsigned long long hi;
} param_desc_t;

typedef struct {
    const char *name;
    int kind;
    const char *array; /* for K_OFS: the array the offset is relative to */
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

/* ========================================================================
   Group A: single loops, constant strides
   ======================================================================== */

/* Unit stride up, snapshots before the updates. */
/* PROG-BEGIN id=1 name=up_unit */
/* IN n 0 12 */
/* OBS i int */
/* OBS x int */
static void prog_1(int32_t n)
{
    int32_t i = 0;
    int32_t x = 5;
    while (i < n) {
        SNAP(1, i);
        SNAP(2, x);
        x = x + 1;
        i++;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=1 */
static void call_1(const arg_t *v) { prog_1((int32_t)v[0].i); }
static const prog_desc_t desc_1 = {
    1, "up_unit", call_1,
    1, {PS("n", 0LL, 12LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Counter going down, accumulator with stride -3. */
/* PROG-BEGIN id=2 name=down_stride3 */
/* IN n 0 12 */
/* OBS i int */
/* OBS y int */
static void prog_2(int32_t n)
{
    int32_t i = n;
    int32_t y = 100;
    while (i > 0) {
        SNAP(1, y);
        y = y - 3;
        i--;
        SNAP(2, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, y);
}
/* PROG-END id=2 */
static void call_2(const arg_t *v) { prog_2((int32_t)v[0].i); }
static const prog_desc_t desc_2 = {
    2, "down_stride3", call_2,
    1, {PS("n", 0LL, 12LL)},
    2, {{"i", K_INT, 0}, {"y", K_INT, 0}}
};

/* Counter with stride 4, accumulator with stride 5. */
/* PROG-BEGIN id=3 name=up_stride4 */
/* IN n 0 30 */
/* OBS i int */
/* OBS x int */
static void prog_3(int32_t n)
{
    int32_t i = 0;
    int32_t x = -7;
    for (i = 0; i < n; i += 4) {
        x += 5;
        SNAP(1, i);
        SNAP(2, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=3 */
static void call_3(const arg_t *v) { prog_3((int32_t)v[0].i); }
static const prog_desc_t desc_3 = {
    3, "up_stride4", call_3,
    1, {PS("n", 0LL, 30LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Four variables with different slopes and types in one loop. */
/* PROG-BEGIN id=4 name=multi_slopes */
/* IN n 0 10 */
/* OBS i int */
/* OBS a int */
/* OBS b int */
/* OBS c long */
/* OBS d int */
static void prog_4(int32_t n)
{
    int32_t i = 0;
    int32_t a = 0;
    int32_t b = 10;
    int64_t c = -3LL;
    int16_t d = 4;
    while (i < n) {
        a += 1;
        b -= 2;
        c += 7LL;
        d = d + 3 - 1;
        SNAP(1, a);
        SNAP(2, b);
        SNAP(3, c);
        SNAP(4, d);
        i++;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, a);
    OBSERVE(2, b);
    OBSERVE(3, c);
    OBSERVE(4, d);
}
/* PROG-END id=4 */
static void call_4(const arg_t *v) { prog_4((int32_t)v[0].i); }
static const prog_desc_t desc_4 = {
    4, "multi_slopes", call_4,
    1, {PS("n", 0LL, 10LL)},
    5, {{"i", K_INT, 0}, {"a", K_INT, 0}, {"b", K_INT, 0}, {"c", K_LONG, 0}, {"d", K_INT, 0}}
};

/* The same variable snapshotted before and after its update. */
/* PROG-BEGIN id=5 name=before_after */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
static void prog_5(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    while (i < n) {
        SNAP(1, x);
        x += 2;
        SNAP(2, x);
        i++;
        SNAP(3, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=5 */
static void call_5(const arg_t *v) { prog_5((int32_t)v[0].i); }
static const prog_desc_t desc_5 = {
    5, "before_after", call_5,
    1, {PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Snapshots before the loop, in it, after it, and after a final update. */
/* PROG-BEGIN id=6 name=snap_outside */
/* IN n 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_6(int32_t n)
{
    int32_t i = 0;
    int32_t x = 1;
    SNAP(1, x);
    for (i = 0; i < n; i++) {
        x += 3;
        SNAP(2, x);
    }
    SNAP(3, x);
    SNAP(4, i);
    x = x - i;
    SNAP(5, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=6 */
static void call_6(const arg_t *v) { prog_6((int32_t)v[0].i); }
static const prog_desc_t desc_6 = {
    6, "snap_outside", call_6,
    1, {PS("n", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Stride -2 that may step over zero; start possibly negative. */
/* PROG-BEGIN id=7 name=down_step2 */
/* IN n -3 15 */
/* OBS i int */
/* OBS c int */
static void prog_7(int32_t n)
{
    int32_t i = n;
    int32_t c = 0;
    while (i > 0) {
        i -= 2;
        c++;
        SNAP(1, i);
        SNAP(2, c);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, c);
}
/* PROG-END id=7 */
static void call_7(const arg_t *v) { prog_7((int32_t)v[0].i); }
static const prog_desc_t desc_7 = {
    7, "down_step2", call_7,
    1, {PS("n", -3LL, 15LL)},
    2, {{"i", K_INT, 0}, {"c", K_INT, 0}}
};

/* Two counters moving towards each other. */
/* PROG-BEGIN id=8 name=converge */
/* IN n 0 14 */
/* OBS lo int */
/* OBS hi int */
static void prog_8(int32_t n)
{
    int32_t lo = 0;
    int32_t hi = n;
    while (lo < hi) {
        SNAP(1, lo);
        SNAP(2, hi);
        lo++;
        hi--;
    }
    /* EPILOGUE */
    OBSERVE(0, lo);
    OBSERVE(1, hi);
}
/* PROG-END id=8 */
static void call_8(const arg_t *v) { prog_8((int32_t)v[0].i); }
static const prog_desc_t desc_8 = {
    8, "converge", call_8,
    1, {PS("n", 0LL, 14LL)},
    2, {{"lo", K_INT, 0}, {"hi", K_INT, 0}}
};

/* 64-bit accumulators with strides beyond 32 bits. */
/* PROG-BEGIN id=9 name=wide_strides */
/* IN n 0 10 */
/* OBS i int */
/* OBS x long */
/* OBS y long */
static void prog_9(int32_t n)
{
    int32_t i = 0;
    int64_t x = 0LL;
    int64_t y = 5LL;
    while (i < n) {
        x += 1000000007LL;
        y -= 4000000000LL;
        i++;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=9 */
static void call_9(const arg_t *v) { prog_9((int32_t)v[0].i); }
static const prog_desc_t desc_9 = {
    9, "wide_strides", call_9,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_LONG, 0}, {"y", K_LONG, 0}}
};

/* Unsigned counter and accumulator, no wrap. */
/* PROG-BEGIN id=10 name=unsigned_counter */
/* IN n 0 12 */
/* OBS i uint */
/* OBS u uint */
static void prog_10(uint32_t n)
{
    uint32_t i = 0U;
    uint32_t u = 7U;
    for (i = 0U; i < n; i++) {
        SNAP(1, u);
        u += 3U;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, u);
}
/* PROG-END id=10 */
static void call_10(const arg_t *v) { prog_10((uint32_t)v[0].u); }
static const prog_desc_t desc_10 = {
    10, "unsigned_counter", call_10,
    1, {PU("n", 0ULL, 12ULL)},
    2, {{"i", K_UINT, 0}, {"u", K_UINT, 0}}
};

/* int8_t counter from a negative start, int16_t accumulator. */
/* PROG-BEGIN id=11 name=small_types */
/* IN n -5 20 */
/* OBS i int */
/* OBS s int */
static void prog_11(int8_t n)
{
    int8_t i = -5;
    int16_t s = 0;
    while (i < n) {
        i++;
        s += 100;
        SNAP(1, i);
        SNAP(2, s);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
}
/* PROG-END id=11 */
static void call_11(const arg_t *v) { prog_11((int8_t)v[0].i); }
static const prog_desc_t desc_11 = {
    11, "small_types", call_11,
    1, {PS("n", -5LL, 20LL)},
    2, {{"i", K_INT, 0}, {"s", K_INT, 0}}
};

/* Start and stride both come from the inputs. */
/* PROG-BEGIN id=12 name=input_start_stride */
/* IN a -6 6 */
/* IN b 1 3 */
/* OBS i int */
/* OBS x int */
static void prog_12(int32_t a, int32_t b)
{
    int32_t i = 0;
    int32_t x = a;
    while (i < 5) {
        x += b;
        i++;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=12 */
static void call_12(const arg_t *v) { prog_12((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_12 = {
    12, "input_start_stride", call_12,
    2, {PS("a", -6LL, 6LL), PS("b", 1LL, 3LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Start anywhere in a wide range, constant stride. */
/* PROG-BEGIN id=13 name=wide_input_start */
/* IN s -1000000 1000000 */
/* OBS i int */
/* OBS x int */
static void prog_13(int32_t s)
{
    int32_t i = 0;
    int32_t x = s;
    while (i < 5) {
        x += 3;
        i++;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=13 */
static void call_13(const arg_t *v) { prog_13((int32_t)v[0].i); }
static const prog_desc_t desc_13 = {
    13, "wide_input_start", call_13,
    1, {PS("s", -1000000LL, 1000000LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* ========================================================================
   Group B: nested loops
   ======================================================================== */

/* Variable modified only in the inner loop. */
/* PROG-BEGIN id=14 name=nest_inner_only */
/* IN n 0 4 */
/* IN m 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_14(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        for (j = 0; j < m; j++) {
            x++;
            SNAP(1, x);
        }
        SNAP(2, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=14 */
static void call_14(const arg_t *v) { prog_14((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_14 = {
    14, "nest_inner_only", call_14,
    2, {PS("n", 0LL, 4LL), PS("m", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Variable modified only in the outer loop, read in the inner one. */
/* PROG-BEGIN id=15 name=nest_outer_only */
/* IN n 0 4 */
/* IN m 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS y int */
static void prog_15(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t y = 0;
    for (i = 0; i < n; i++) {
        y += 3;
        for (j = 0; j < m; j++) {
            SNAP(1, y);
        }
        SNAP(2, j);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, y);
}
/* PROG-END id=15 */
static void call_15(const arg_t *v) { prog_15((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_15 = {
    15, "nest_outer_only", call_15,
    2, {PS("n", 0LL, 4LL), PS("m", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"y", K_INT, 0}}
};

/* Variable modified in both loops with different strides. */
/* PROG-BEGIN id=16 name=nest_both */
/* IN n 0 4 */
/* IN m 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS z int */
static void prog_16(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t z = 0;
    for (i = 0; i < n; i++) {
        z++;
        for (j = 0; j < m; j++) {
            z += 2;
            SNAP(1, z);
        }
        SNAP(2, z);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, z);
}
/* PROG-END id=16 */
static void call_16(const arg_t *v) { prog_16((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_16 = {
    16, "nest_both", call_16,
    2, {PS("n", 0LL, 4LL), PS("m", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"z", K_INT, 0}}
};

/* Inner bound is the outer counter. */
/* PROG-BEGIN id=17 name=nest_triangular */
/* IN n 0 7 */
/* OBS i int */
/* OBS j int */
/* OBS t int */
static void prog_17(int32_t n)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t t = 0;
    for (i = 0; i < n; i++) {
        for (j = 0; j < i; j++) {
            t++;
            SNAP(1, t);
            SNAP(2, j);
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, t);
}
/* PROG-END id=17 */
static void call_17(const arg_t *v) { prog_17((int32_t)v[0].i); }
static const prog_desc_t desc_17 = {
    17, "nest_triangular", call_17,
    1, {PS("n", 0LL, 7LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"t", K_INT, 0}}
};

/* Inner counter starts at the outer counter. */
/* PROG-BEGIN id=18 name=nest_inner_from_outer */
/* IN n 0 6 */
/* OBS i int */
/* OBS j int */
/* OBS t int */
static void prog_18(int32_t n)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t t = 0;
    for (i = 0; i < n; i++) {
        for (j = i; j < n; j++) {
            t += 2;
            SNAP(1, j);
        }
        SNAP(2, t);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, t);
}
/* PROG-END id=18 */
static void call_18(const arg_t *v) { prog_18((int32_t)v[0].i); }
static const prog_desc_t desc_18 = {
    18, "nest_inner_from_outer", call_18,
    1, {PS("n", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"t", K_INT, 0}}
};

/* Variable reset at the start of each outer iteration. */
/* PROG-BEGIN id=19 name=nest_reset */
/* IN n 0 4 */
/* IN m 0 5 */
/* OBS i int */
/* OBS j int */
/* OBS k int */
/* OBS s int */
static void prog_19(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t k = 0;
    int32_t s = 0;
    for (i = 0; i < n; i++) {
        k = 0;
        for (j = 0; j < m; j++) {
            k += 2;
            SNAP(1, k);
        }
        SNAP(2, k);
        s += k;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, k);
    OBSERVE(3, s);
}
/* PROG-END id=19 */
static void call_19(const arg_t *v) { prog_19((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_19 = {
    19, "nest_reset", call_19,
    2, {PS("n", 0LL, 4LL), PS("m", 0LL, 5LL)},
    4, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"k", K_INT, 0}, {"s", K_INT, 0}}
};

/* Depth 3, variable modified only in the innermost loop. */
/* PROG-BEGIN id=20 name=nest3_inner_only */
/* IN a 0 3 */
/* IN b 0 3 */
/* IN c 0 3 */
/* OBS i int */
/* OBS j int */
/* OBS k int */
/* OBS x int */
static void prog_20(int32_t a, int32_t b, int32_t c)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t k = 0;
    int32_t x = 0;
    for (i = 0; i < a; i++) {
        for (j = 0; j < b; j++) {
            for (k = 0; k < c; k++) {
                x++;
                SNAP(1, x);
            }
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, k);
    OBSERVE(3, x);
}
/* PROG-END id=20 */
static void call_20(const arg_t *v) { prog_20((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_20 = {
    20, "nest3_inner_only", call_20,
    3, {PS("a", 0LL, 3LL), PS("b", 0LL, 3LL), PS("c", 0LL, 3LL)},
    4, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"k", K_INT, 0}, {"x", K_INT, 0}}
};

/* Depth 3, one variable modified at every level, one only in the middle. */
/* PROG-BEGIN id=21 name=nest3_all_levels */
/* IN a 0 3 */
/* IN b 0 2 */
/* IN c 0 2 */
/* OBS i int */
/* OBS j int */
/* OBS k int */
/* OBS x int */
/* OBS y int */
static void prog_21(int32_t a, int32_t b, int32_t c)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t k = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < a; i++) {
        x += 1;
        for (j = 0; j < b; j++) {
            x += 10;
            y -= 1;
            for (k = 0; k < c; k++) {
                x += 100;
                SNAP(1, x);
                SNAP(2, y);
            }
            SNAP(3, y);
        }
        SNAP(4, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, k);
    OBSERVE(3, x);
    OBSERVE(4, y);
}
/* PROG-END id=21 */
static void call_21(const arg_t *v) { prog_21((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_21 = {
    21, "nest3_all_levels", call_21,
    3, {PS("a", 0LL, 3LL), PS("b", 0LL, 2LL), PS("c", 0LL, 2LL)},
    5, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"k", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Depth 3 with each bound depending on the enclosing counter. */
/* PROG-BEGIN id=22 name=nest3_dependent */
/* IN n 0 5 */
/* OBS i int */
/* OBS j int */
/* OBS k int */
/* OBS c int */
static void prog_22(int32_t n)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t k = 0;
    int32_t c = 0;
    for (i = 0; i < n; i++) {
        for (j = 0; j <= i; j++) {
            for (k = 0; k < j; k++) {
                c++;
                SNAP(1, c);
                SNAP(2, k);
            }
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, k);
    OBSERVE(3, c);
}
/* PROG-END id=22 */
static void call_22(const arg_t *v) { prog_22((int32_t)v[0].i); }
static const prog_desc_t desc_22 = {
    22, "nest3_dependent", call_22,
    1, {PS("n", 0LL, 5LL)},
    4, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"k", K_INT, 0}, {"c", K_INT, 0}}
};

/* Nested while loops counting down, inner start is the outer counter. */
/* PROG-BEGIN id=23 name=nest_while_down */
/* IN n 0 7 */
/* OBS i int */
/* OBS j int */
/* OBS s int */
static void prog_23(int32_t n)
{
    int32_t i = n;
    int32_t j = 0;
    int32_t s = 0;
    while (i > 0) {
        j = i;
        while (j > 0) {
            j -= 2;
            s++;
            SNAP(1, j);
        }
        i--;
        SNAP(2, s);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, s);
}
/* PROG-END id=23 */
static void call_23(const arg_t *v) { prog_23((int32_t)v[0].i); }
static const prog_desc_t desc_23 = {
    23, "nest_while_down", call_23,
    1, {PS("n", 0LL, 7LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"s", K_INT, 0}}
};

/* Two loops in sequence on the same variables, different strides. */
/* PROG-BEGIN id=24 name=sequential_loops */
/* IN n 0 8 */
/* IN m 0 3 */
/* OBS i int */
/* OBS x int */
static void prog_24(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        x += 2;
        SNAP(1, x);
    }
    SNAP(2, x);
    for (i = 0; i < m; i++) {
        x -= 5;
        SNAP(3, x);
    }
    SNAP(4, i);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=24 */
static void call_24(const arg_t *v) { prog_24((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_24 = {
    24, "sequential_loops", call_24,
    2, {PS("n", 0LL, 8LL), PS("m", 0LL, 3LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Inner loop that runs zero times for the first outer iterations. */
/* PROG-BEGIN id=25 name=nest_inner_sometimes_empty */
/* IN n 0 8 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_25(int32_t n)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        for (j = 3; j < i; j++) {
            x++;
            SNAP(1, x);
        }
        SNAP(2, j);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=25 */
static void call_25(const arg_t *v) { prog_25((int32_t)v[0].i); }
static const prog_desc_t desc_25 = {
    25, "nest_inner_sometimes_empty", call_25,
    1, {PS("n", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Variable reset to the outer counter, then stepped in the inner loop. */
/* PROG-BEGIN id=26 name=nest_reset_to_outer */
/* IN n 0 5 */
/* IN m 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS k int */
static void prog_26(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t k = 0;
    for (i = 0; i < n; i++) {
        k = i;
        for (j = 0; j < m; j++) {
            k += 3;
            SNAP(1, k);
        }
        SNAP(2, k);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, k);
}
/* PROG-END id=26 */
static void call_26(const arg_t *v) { prog_26((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_26 = {
    26, "nest_reset_to_outer", call_26,
    2, {PS("n", 0LL, 5LL), PS("m", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"k", K_INT, 0}}
};

/* Variable stepped in the inner loop and corrected after it. */
/* PROG-BEGIN id=27 name=nest_outer_after_inner */
/* IN n 0 6 */
/* OBS i int */
/* OBS j int */
/* OBS w int */
/* OBS v int */
static void prog_27(int32_t n)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t w = 0;
    int32_t v = 0;
    for (i = 0; i < n; i++) {
        for (j = 0; j < 3; j++) {
            w += 1;
            SNAP(1, w);
        }
        w -= 2;
        v += w;
        SNAP(2, v);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, w);
    OBSERVE(3, v);
}
/* PROG-END id=27 */
static void call_27(const arg_t *v) { prog_27((int32_t)v[0].i); }
static const prog_desc_t desc_27 = {
    27, "nest_outer_after_inner", call_27,
    1, {PS("n", 0LL, 6LL)},
    4, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"w", K_INT, 0}, {"v", K_INT, 0}}
};

/* ========================================================================
   Group C: branch-conditional updates
   ======================================================================== */

/* Increment on one branch only. */
/* PROG-BEGIN id=28 name=branch_one_side */
/* IN n 0 12 */
/* OBS i int */
/* OBS x int */
static void prog_28(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        if (i % 2 == 0) {
            x++;
        }
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=28 */
static void call_28(const arg_t *v) { prog_28((int32_t)v[0].i); }
static const prog_desc_t desc_28 = {
    28, "branch_one_side", call_28,
    1, {PS("n", 0LL, 12LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* A different stride on each branch. */
/* PROG-BEGIN id=29 name=branch_two_strides */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
static void prog_29(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        if (i < 3) {
            x += 1;
        } else {
            x += 4;
        }
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=29 */
static void call_29(const arg_t *v) { prog_29((int32_t)v[0].i); }
static const prog_desc_t desc_29 = {
    29, "branch_two_strides", call_29,
    1, {PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* The sign of the stride depends on an input. */
/* PROG-BEGIN id=30 name=branch_input_sign */
/* IN n 0 6 */
/* IN m -1 1 */
/* OBS i int */
/* OBS x int */
static void prog_30(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        if (m > 0) {
            x += 2;
        } else {
            x -= 2;
        }
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=30 */
static void call_30(const arg_t *v) { prog_30((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_30 = {
    30, "branch_input_sign", call_30,
    2, {PS("n", 0LL, 6LL), PS("m", -1LL, 1LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* The stride is an input of either sign. */
/* PROG-BEGIN id=31 name=stride_is_input */
/* IN n 0 6 */
/* IN k -3 3 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_31(int32_t n, int32_t k)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 1;
    for (i = 0; i < n; i++) {
        x += k;
        y -= k;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=31 */
static void call_31(const arg_t *v) { prog_31((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_31 = {
    31, "stride_is_input", call_31,
    2, {PS("n", 0LL, 6LL), PS("k", -3LL, 3LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Each branch updates a different variable. */
/* PROG-BEGIN id=32 name=branch_two_vars */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_32(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < n; i++) {
        if (i % 3 == 1) {
            x += 2;
        } else {
            y -= 1;
        }
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=32 */
static void call_32(const arg_t *v) { prog_32((int32_t)v[0].i); }
static const prog_desc_t desc_32 = {
    32, "branch_two_vars", call_32,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* One branch assigns a constant, the other increments. */
/* PROG-BEGIN id=33 name=branch_assign_const */
/* IN n 0 8 */
/* OBS i int */
/* OBS x int */
static void prog_33(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        if (i == 2) {
            x = 50;
        } else {
            x++;
        }
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=33 */
static void call_33(const arg_t *v) { prog_33((int32_t)v[0].i); }
static const prog_desc_t desc_33 = {
    33, "branch_assign_const", call_33,
    1, {PS("n", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* The stride is a variable chosen before the loop. */
/* PROG-BEGIN id=34 name=stride_var_before */
/* IN n 0 8 */
/* IN m 0 1 */
/* OBS i int */
/* OBS s int */
/* OBS x int */
static void prog_34(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t s = 1;
    int32_t x = 0;
    if (m != 0) {
        s = 3;
    }
    for (i = 0; i < n; i++) {
        x += s;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
    OBSERVE(2, x);
}
/* PROG-END id=34 */
static void call_34(const arg_t *v) { prog_34((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_34 = {
    34, "stride_var_before", call_34,
    2, {PS("n", 0LL, 8LL), PS("m", 0LL, 1LL)},
    3, {{"i", K_INT, 0}, {"s", K_INT, 0}, {"x", K_INT, 0}}
};

/* Two variables with opposite strides under one condition. */
/* PROG-BEGIN id=35 name=branch_opposed */
/* IN n 0 9 */
/* IN m 0 2 */
/* OBS i int */
/* OBS up int */
/* OBS dn int */
static void prog_35(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t up = 0;
    int32_t dn = 0;
    for (i = 0; i < n; i++) {
        if (i >= m) {
            up += 2;
            dn -= 2;
        }
        SNAP(1, up);
        SNAP(2, dn);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, up);
    OBSERVE(2, dn);
}
/* PROG-END id=35 */
static void call_35(const arg_t *v) { prog_35((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_35 = {
    35, "branch_opposed", call_35,
    2, {PS("n", 0LL, 9LL), PS("m", 0LL, 2LL)},
    3, {{"i", K_INT, 0}, {"up", K_INT, 0}, {"dn", K_INT, 0}}
};

/* Three strides selected by the counter. */
/* PROG-BEGIN id=36 name=branch_else_if */
/* IN n 0 12 */
/* OBS i int */
/* OBS x int */
static void prog_36(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        if (i < 4) {
            x += 1;
        } else if (i < 8) {
            x += 2;
        } else {
            x -= 3;
        }
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=36 */
static void call_36(const arg_t *v) { prog_36((int32_t)v[0].i); }
static const prog_desc_t desc_36 = {
    36, "branch_else_if", call_36,
    1, {PS("n", 0LL, 12LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Branch inside nested loops on the parity of both counters. */
/* PROG-BEGIN id=37 name=branch_nested_parity */
/* IN n 0 4 */
/* IN m 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS e int */
/* OBS o int */
static void prog_37(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t e = 0;
    int32_t o = 0;
    for (i = 0; i < n; i++) {
        for (j = 0; j < m; j++) {
            if ((i + j) % 2 == 0) {
                e++;
            } else {
                o++;
            }
            SNAP(1, e);
            SNAP(2, o);
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, e);
    OBSERVE(3, o);
}
/* PROG-END id=37 */
static void call_37(const arg_t *v) { prog_37((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_37 = {
    37, "branch_nested_parity", call_37,
    2, {PS("n", 0LL, 4LL), PS("m", 0LL, 4LL)},
    4, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"e", K_INT, 0}, {"o", K_INT, 0}}
};

/* ========================================================================
   Group D: break, continue, do-while, zero-trip and input-dependent trip counts
   ======================================================================== */

/* while (1) left by break when the counter reaches an input. */
/* PROG-BEGIN id=38 name=break_at_input */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
static void prog_38(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    while (1) {
        if (i >= n) {
            break;
        }
        i++;
        x += 2;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=38 */
static void call_38(const arg_t *v) { prog_38((int32_t)v[0].i); }
static const prog_desc_t desc_38 = {
    38, "break_at_input", call_38,
    1, {PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Bounded for loop left early for some inputs only. */
/* PROG-BEGIN id=39 name=for_break_mid */
/* IN n -2 22 */
/* OBS i int */
/* OBS x int */
static void prog_39(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 20; i++) {
        if (i == n) {
            break;
        }
        x += 3;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=39 */
static void call_39(const arg_t *v) { prog_39((int32_t)v[0].i); }
static const prog_desc_t desc_39 = {
    39, "for_break_mid", call_39,
    1, {PS("n", -2LL, 22LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* continue skips the update every third iteration. */
/* PROG-BEGIN id=40 name=continue_mod */
/* IN n 0 12 */
/* OBS i int */
/* OBS x int */
static void prog_40(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        if (i % 3 == 0) {
            continue;
        }
        x++;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=40 */
static void call_40(const arg_t *v) { prog_40((int32_t)v[0].i); }
static const prog_desc_t desc_40 = {
    40, "continue_mod", call_40,
    1, {PS("n", 0LL, 12LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* continue in a while loop whose counter is updated first. */
/* PROG-BEGIN id=41 name=continue_while */
/* IN n 0 10 */
/* OBS i int */
/* OBS y int */
static void prog_41(int32_t n)
{
    int32_t i = 0;
    int32_t y = 0;
    while (i < n) {
        i++;
        if (i == 4) {
            continue;
        }
        y += 2;
        SNAP(1, y);
        SNAP(2, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, y);
}
/* PROG-END id=41 */
static void call_41(const arg_t *v) { prog_41((int32_t)v[0].i); }
static const prog_desc_t desc_41 = {
    41, "continue_while", call_41,
    1, {PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"y", K_INT, 0}}
};

/* do-while that always runs once. */
/* PROG-BEGIN id=42 name=do_while_up */
/* IN n -2 8 */
/* OBS i int */
/* OBS x int */
static void prog_42(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    do {
        x += 2;
        i++;
        SNAP(1, x);
    } while (i < n);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=42 */
static void call_42(const arg_t *v) { prog_42((int32_t)v[0].i); }
static const prog_desc_t desc_42 = {
    42, "do_while_up", call_42,
    1, {PS("n", -2LL, 8LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* do-while counting down to an input. */
/* PROG-BEGIN id=43 name=do_while_down */
/* IN n -6 4 */
/* OBS i int */
/* OBS c int */
static void prog_43(int32_t n)
{
    int32_t i = 5;
    int32_t c = 0;
    do {
        i--;
        c += 3;
        SNAP(1, i);
    } while (i > n);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, c);
}
/* PROG-END id=43 */
static void call_43(const arg_t *v) { prog_43((int32_t)v[0].i); }
static const prog_desc_t desc_43 = {
    43, "do_while_down", call_43,
    1, {PS("n", -6LL, 4LL)},
    2, {{"i", K_INT, 0}, {"c", K_INT, 0}}
};

/* Exit test between two updates. */
/* PROG-BEGIN id=44 name=update_in_middle */
/* IN n -2 10 */
/* OBS x int */
/* OBS y int */
static void prog_44(int32_t n)
{
    int32_t x = 0;
    int32_t y = 0;
    while (1) {
        x++;
        SNAP(1, x);
        if (x > n) {
            break;
        }
        y -= 1;
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, y);
}
/* PROG-END id=44 */
static void call_44(const arg_t *v) { prog_44((int32_t)v[0].i); }
static const prog_desc_t desc_44 = {
    44, "update_in_middle", call_44,
    1, {PS("n", -2LL, 10LL)},
    2, {{"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Loop that does not run for half of the inputs. */
/* PROG-BEGIN id=45 name=zero_trip */
/* IN n -5 5 */
/* OBS i int */
/* OBS x int */
static void prog_45(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        x += 7;
        SNAP(1, x);
    }
    SNAP(2, i);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=45 */
static void call_45(const arg_t *v) { prog_45((int32_t)v[0].i); }
static const prog_desc_t desc_45 = {
    45, "zero_trip", call_45,
    1, {PS("n", -5LL, 5LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Both loop bounds are inputs; often zero iterations. */
/* PROG-BEGIN id=46 name=bounds_two_inputs */
/* IN a -4 6 */
/* IN b -4 6 */
/* OBS i int */
/* OBS c int */
static void prog_46(int32_t a, int32_t b)
{
    int32_t i = 0;
    int32_t c = 0;
    for (i = a; i < b; i++) {
        c++;
        SNAP(1, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, c);
}
/* PROG-END id=46 */
static void call_46(const arg_t *v) { prog_46((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_46 = {
    46, "bounds_two_inputs", call_46,
    2, {PS("a", -4LL, 6LL), PS("b", -4LL, 6LL)},
    2, {{"i", K_INT, 0}, {"c", K_INT, 0}}
};

/* break leaves only the inner loop. */
/* PROG-BEGIN id=47 name=break_inner_only */
/* IN n 0 5 */
/* IN m 0 5 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_47(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        for (j = 0; j < 6; j++) {
            if (j == m) {
                break;
            }
            x++;
        }
        SNAP(1, x);
        SNAP(2, j);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=47 */
static void call_47(const arg_t *v) { prog_47((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_47 = {
    47, "break_inner_only", call_47,
    2, {PS("n", 0LL, 5LL), PS("m", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* break and continue in the same loop. */
/* PROG-BEGIN id=48 name=break_and_continue */
/* IN n 0 15 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_48(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < n; i++) {
        if (i == 11) {
            break;
        }
        y += 1;
        if (i % 4 == 2) {
            continue;
        }
        x += 2;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=48 */
static void call_48(const arg_t *v) { prog_48((int32_t)v[0].i); }
static const prog_desc_t desc_48 = {
    48, "break_and_continue", call_48,
    1, {PS("n", 0LL, 15LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* do-while nested in a for loop, trip count from the outer counter. */
/* PROG-BEGIN id=49 name=do_in_for */
/* IN n 0 5 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_49(int32_t n)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        j = 0;
        do {
            j++;
            x += 1;
            SNAP(1, x);
        } while (j < i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=49 */
static void call_49(const arg_t *v) { prog_49((int32_t)v[0].i); }
static const prog_desc_t desc_49 = {
    49, "do_in_for", call_49,
    1, {PS("n", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* ========================================================================
   Group E: pointers stepping over local arrays (observed as byte offsets)
   ======================================================================== */

/* p++ over 1-byte elements. */
/* PROG-BEGIN id=50 name=ptr_inc_u8 */
/* IN n 0 8 */
/* OBS i int */
/* OBS p ofs a */
static void prog_50(int32_t n)
{
    uint8_t a[8] = {0};
    uint8_t *p = a;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        *p = (uint8_t)(i + 1);
        p++;
        SNAP(1, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=50 */
static void call_50(const arg_t *v) { prog_50((int32_t)v[0].i); }
static const prog_desc_t desc_50 = {
    50, "ptr_inc_u8", call_50,
    1, {PS("n", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* p += 2 over 2-byte elements. */
/* PROG-BEGIN id=51 name=ptr_step2_u16 */
/* IN n 0 5 */
/* OBS i int */
/* OBS p ofs a */
static void prog_51(int32_t n)
{
    uint16_t a[10] = {0};
    uint16_t *p = a;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        SNAP(1, p);
        *p = (uint16_t)(i * 3);
        p += 2;
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=51 */
static void call_51(const arg_t *v) { prog_51((int32_t)v[0].i); }
static const prog_desc_t desc_51 = {
    51, "ptr_step2_u16", call_51,
    1, {PS("n", 0LL, 5LL)},
    2, {{"i", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* p -= 1 over 4-byte elements, from an input position down to the start. */
/* PROG-BEGIN id=52 name=ptr_dec_u32 */
/* IN n 0 8 */
/* OBS s uint */
/* OBS p ofs a */
static void prog_52(int32_t n)
{
    uint32_t a[8] = {0};
    uint32_t *p = a + n;
    uint32_t s = 0U;
    while (p != a) {
        p -= 1;
        *p = 5U;
        s += *p;
        SNAP(1, p);
    }
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=52 */
static void call_52(const arg_t *v) { prog_52((int32_t)v[0].i); }
static const prog_desc_t desc_52 = {
    52, "ptr_dec_u32", call_52,
    1, {PS("n", 0LL, 8LL)},
    2, {{"s", K_UINT, 0}, {"p", K_OFS, "a"}}
};

/* p = p + i over 8-byte elements (quadratic offset). */
/* PROG-BEGIN id=53 name=ptr_plus_i_u64 */
/* IN n 0 6 */
/* OBS i int */
/* OBS s ulong */
/* OBS p ofs a */
static void prog_53(int32_t n)
{
    uint64_t a[16] = {0};
    uint64_t *p = a;
    uint64_t s = 0ULL;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        p = p + i;
        *p = *p + 1ULL;
        s += *p;
        SNAP(1, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
    OBSERVE(2, p);
    OBSERVE_BASE(2, a);
}
/* PROG-END id=53 */
static void call_53(const arg_t *v) { prog_53((int32_t)v[0].i); }
static const prog_desc_t desc_53 = {
    53, "ptr_plus_i_u64", call_53,
    1, {PS("n", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"s", K_ULONG, 0}, {"p", K_OFS, "a"}}
};

/* Reading through a stepping pointer to 8-byte signed elements. */
/* PROG-BEGIN id=54 name=ptr_sum_i64 */
/* IN n 0 6 */
/* OBS i int */
/* OBS s long */
/* OBS p ofs a */
static void prog_54(int32_t n)
{
    int64_t a[6] = {0};
    int64_t *p = a;
    int64_t s = 0LL;
    int32_t i = 0;
    for (i = 0; i < 6; i++) {
        a[i] = (int64_t)i * 1000000000LL;
    }
    for (i = 0; i < n; i++) {
        s += *p;
        p++;
        SNAP(1, p);
        SNAP(2, s);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
    OBSERVE(2, p);
    OBSERVE_BASE(2, a);
}
/* PROG-END id=54 */
static void call_54(const arg_t *v) { prog_54((int32_t)v[0].i); }
static const prog_desc_t desc_54 = {
    54, "ptr_sum_i64", call_54,
    1, {PS("n", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"s", K_LONG, 0}, {"p", K_OFS, "a"}}
};

/* Two pointers into the same array moving towards each other. */
/* PROG-BEGIN id=55 name=ptr_two_ends */
/* IN n 0 9 */
/* OBS p ofs a */
/* OBS q ofs a */
static void prog_55(int32_t n)
{
    int16_t a[9] = {0};
    int16_t *p = a;
    int16_t *q = a + n;
    while (p < q) {
        p++;
        q--;
        SNAP(1, p);
        SNAP(2, q);
    }
    /* EPILOGUE */
    OBSERVE(0, p);
    OBSERVE_BASE(0, a);
    OBSERVE(1, q);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=55 */
static void call_55(const arg_t *v) { prog_55((int32_t)v[0].i); }
static const prog_desc_t desc_55 = {
    55, "ptr_two_ends", call_55,
    1, {PS("n", 0LL, 9LL)},
    2, {{"p", K_OFS, "a"}, {"q", K_OFS, "a"}}
};

/* Pointer reset at each outer iteration, stepped in the inner loop. */
/* PROG-BEGIN id=56 name=ptr_nest_reset */
/* IN n 0 3 */
/* IN m 0 6 */
/* OBS i int */
/* OBS j int */
/* OBS p ofs a */
static void prog_56(int32_t n, int32_t m)
{
    uint32_t a[6] = {0};
    uint32_t *p = a;
    int32_t i = 0;
    int32_t j = 0;
    for (i = 0; i < n; i++) {
        p = a;
        for (j = 0; j < m; j++) {
            *p += 1U;
            p++;
            SNAP(1, p);
        }
        SNAP(2, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, p);
    OBSERVE_BASE(2, a);
}
/* PROG-END id=56 */
static void call_56(const arg_t *v) { prog_56((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_56 = {
    56, "ptr_nest_reset", call_56,
    2, {PS("n", 0LL, 3LL), PS("m", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* Pointer step of 1 or 2 elements depending on the branch. */
/* PROG-BEGIN id=57 name=ptr_cond_step */
/* IN n 0 8 */
/* OBS i int */
/* OBS p ofs a */
static void prog_57(int32_t n)
{
    int16_t a[16] = {0};
    int16_t *p = a;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        if (i % 2 == 0) {
            p += 1;
        } else {
            p += 2;
        }
        SNAP(1, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=57 */
static void call_57(const arg_t *v) { prog_57((int32_t)v[0].i); }
static const prog_desc_t desc_57 = {
    57, "ptr_cond_step", call_57,
    1, {PS("n", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* Loop guarded by a pointer comparison. */
/* PROG-BEGIN id=58 name=ptr_guard_cmp */
/* IN n 0 7 */
/* OBS c int */
/* OBS p ofs a */
static void prog_58(int32_t n)
{
    uint8_t a[7] = {0};
    uint8_t *p = a;
    int32_t c = 0;
    for (p = a; p < a + n; p++) {
        *p = 1;
        c++;
        SNAP(1, p);
    }
    /* EPILOGUE */
    OBSERVE(0, c);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=58 */
static void call_58(const arg_t *v) { prog_58((int32_t)v[0].i); }
static const prog_desc_t desc_58 = {
    58, "ptr_guard_cmp", call_58,
    1, {PS("n", 0LL, 7LL)},
    2, {{"c", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* Pointer stride is an input. */
/* PROG-BEGIN id=59 name=ptr_input_stride */
/* IN n 0 4 */
/* IN k 1 3 */
/* OBS i int */
/* OBS p ofs a */
static void prog_59(int32_t n, int32_t k)
{
    int32_t a[13] = {0};
    int32_t *p = a;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        *p = i;
        p = p + k;
        SNAP(1, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=59 */
static void call_59(const arg_t *v) { prog_59((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_59 = {
    59, "ptr_input_stride", call_59,
    2, {PS("n", 0LL, 4LL), PS("k", 1LL, 3LL)},
    2, {{"i", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* Pointer recomputed from the array and a tracked index. */
/* PROG-BEGIN id=60 name=ptr_from_index */
/* IN n 0 8 */
/* OBS i int */
/* OBS p ofs a */
static void prog_60(int32_t n)
{
    uint32_t a[9] = {0};
    uint32_t *p = a;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        p = a + i;
        *p = (uint32_t)i;
        SNAP(1, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=60 */
static void call_60(const arg_t *v) { prog_60((int32_t)v[0].i); }
static const prog_desc_t desc_60 = {
    60, "ptr_from_index", call_60,
    1, {PS("n", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* Pointer set to the address of an indexed element. */
/* PROG-BEGIN id=61 name=ptr_addr_of_elem */
/* IN n 0 6 */
/* OBS i int */
/* OBS p ofs a */
static void prog_61(int32_t n)
{
    int8_t a[8] = {0};
    int8_t *p = a;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        p = &a[i + 1];
        *p = (int8_t)(-i);
        SNAP(1, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=61 */
static void call_61(const arg_t *v) { prog_61((int32_t)v[0].i); }
static const prog_desc_t desc_61 = {
    61, "ptr_addr_of_elem", call_61,
    1, {PS("n", 0LL, 6LL)},
    2, {{"i", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* p = p - 2 from one past the end. */
/* PROG-BEGIN id=62 name=ptr_minus_2_i16 */
/* IN n 0 6 */
/* OBS i int */
/* OBS p ofs a */
static void prog_62(int32_t n)
{
    int16_t a[12] = {0};
    int16_t *p = a + 12;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        p = p - 2;
        *p = (int16_t)i;
        SNAP(1, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=62 */
static void call_62(const arg_t *v) { prog_62((int32_t)v[0].i); }
static const prog_desc_t desc_62 = {
    62, "ptr_minus_2_i16", call_62,
    1, {PS("n", 0LL, 6LL)},
    2, {{"i", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* Two pointers into arrays of 1-byte and 8-byte elements. */
/* PROG-BEGIN id=63 name=ptr_two_arrays */
/* IN n 0 6 */
/* OBS i int */
/* OBS p ofs a */
/* OBS q ofs b */
static void prog_63(int32_t n)
{
    uint8_t a[6] = {0};
    uint64_t b[6] = {0};
    uint8_t *p = a;
    uint64_t *q = b;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        *p = (uint8_t)i;
        *q = (uint64_t)i;
        p++;
        q++;
        SNAP(1, p);
        SNAP(2, q);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
    OBSERVE(2, q);
    OBSERVE_BASE(2, b);
}
/* PROG-END id=63 */
static void call_63(const arg_t *v) { prog_63((int32_t)v[0].i); }
static const prog_desc_t desc_63 = {
    63, "ptr_two_arrays", call_63,
    1, {PS("n", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"p", K_OFS, "a"}, {"q", K_OFS, "b"}}
};

/* Pointer advanced in the inner loop and never reset. */
/* PROG-BEGIN id=64 name=ptr_nested_advance */
/* IN n 0 3 */
/* IN m 0 3 */
/* OBS i int */
/* OBS j int */
/* OBS p ofs a */
static void prog_64(int32_t n, int32_t m)
{
    uint16_t a[10] = {0};
    uint16_t *p = a;
    int32_t i = 0;
    int32_t j = 0;
    for (i = 0; i < n; i++) {
        for (j = 0; j < m; j++) {
            *p = (uint16_t)(i + j);
            p++;
            SNAP(1, p);
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, p);
    OBSERVE_BASE(2, a);
}
/* PROG-END id=64 */
static void call_64(const arg_t *v) { prog_64((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_64 = {
    64, "ptr_nested_advance", call_64,
    2, {PS("n", 0LL, 3LL), PS("m", 0LL, 3LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* Pointer alternately moved forward and backward (not affine). */
/* PROG-BEGIN id=65 name=ptr_back_and_forth */
/* IN n 0 10 */
/* OBS i int */
/* OBS p ofs a */
static void prog_65(int32_t n)
{
    int32_t a[4] = {0};
    int32_t *p = a + 1;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        if (i % 2 == 0) {
            p += 2;
        } else {
            p -= 2;
        }
        *p = i;
        SNAP(1, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=65 */
static void call_65(const arg_t *v) { prog_65((int32_t)v[0].i); }
static const prog_desc_t desc_65 = {
    65, "ptr_back_and_forth", call_65,
    1, {PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* Pointer scan left by break when a marker element is found. */
/* PROG-BEGIN id=66 name=ptr_break */
/* IN n 0 8 */
/* OBS i int */
/* OBS p ofs a */
static void prog_66(int32_t n)
{
    uint32_t a[8] = {0};
    uint32_t *p = a;
    int32_t i = 0;
    for (i = 0; i < 8; i++) {
        a[i] = (uint32_t)i;
    }
    a[5] = 99U;
    i = 0;
    while (i < n) {
        if (*p == 99U) {
            break;
        }
        p++;
        i++;
        SNAP(1, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, p);
    OBSERVE_BASE(1, a);
}
/* PROG-END id=66 */
static void call_66(const arg_t *v) { prog_66((int32_t)v[0].i); }
static const prog_desc_t desc_66 = {
    66, "ptr_break", call_66,
    1, {PS("n", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* ========================================================================
   Group F: unsigned wraparound, narrowing conversions, counters near type limits
   ======================================================================== */

/* 8-bit unsigned accumulator that wraps from the second iteration. */
/* PROG-BEGIN id=67 name=wrap_u8 */
/* IN n 0 12 */
/* OBS i int */
/* OBS x uint */
static void prog_67(int32_t n)
{
    int32_t i = 0;
    uint8_t x = 200;
    for (i = 0; i < n; i++) {
        x += 37;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=67 */
static void call_67(const arg_t *v) { prog_67((int32_t)v[0].i); }
static const prog_desc_t desc_67 = {
    67, "wrap_u8", call_67,
    1, {PS("n", 0LL, 12LL)},
    2, {{"i", K_INT, 0}, {"x", K_UINT, 0}}
};

/* 16-bit unsigned accumulator that wraps at the first iteration. */
/* PROG-BEGIN id=68 name=wrap_u16 */
/* IN n 0 10 */
/* OBS i int */
/* OBS x uint */
static void prog_68(int32_t n)
{
    int32_t i = 0;
    uint16_t x = 60000;
    for (i = 0; i < n; i++) {
        x += 9001;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=68 */
static void call_68(const arg_t *v) { prog_68((int32_t)v[0].i); }
static const prog_desc_t desc_68 = {
    68, "wrap_u16", call_68,
    1, {PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"x", K_UINT, 0}}
};

/* 32-bit unsigned accumulator that wraps at the fourth iteration. */
/* PROG-BEGIN id=69 name=wrap_u32 */
/* IN n 0 9 */
/* OBS i int */
/* OBS x uint */
static void prog_69(int32_t n)
{
    int32_t i = 0;
    uint32_t x = 5U;
    for (i = 0; i < n; i++) {
        x += 0x40000000U;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=69 */
static void call_69(const arg_t *v) { prog_69((int32_t)v[0].i); }
static const prog_desc_t desc_69 = {
    69, "wrap_u32", call_69,
    1, {PS("n", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_UINT, 0}}
};

/* 64-bit unsigned accumulator that wraps at the fourth iteration. */
/* PROG-BEGIN id=70 name=wrap_u64 */
/* IN n 0 9 */
/* OBS i int */
/* OBS x ulong */
static void prog_70(int32_t n)
{
    int32_t i = 0;
    uint64_t x = 9ULL;
    for (i = 0; i < n; i++) {
        x += 0x4000000000000000ULL;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=70 */
static void call_70(const arg_t *v) { prog_70((int32_t)v[0].i); }
static const prog_desc_t desc_70 = {
    70, "wrap_u64", call_70,
    1, {PS("n", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_ULONG, 0}}
};

/* 8-bit unsigned accumulator that wraps below zero. */
/* PROG-BEGIN id=71 name=wrap_u8_down */
/* IN n 0 10 */
/* OBS i int */
/* OBS x uint */
static void prog_71(int32_t n)
{
    int32_t i = 0;
    uint8_t x = 5;
    for (i = 0; i < n; i++) {
        x -= 3;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=71 */
static void call_71(const arg_t *v) { prog_71((int32_t)v[0].i); }
static const prog_desc_t desc_71 = {
    71, "wrap_u8_down", call_71,
    1, {PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"x", K_UINT, 0}}
};

/* 32-bit unsigned value stepped down through zero for small starts. */
/* PROG-BEGIN id=72 name=wrap_u32_through_zero */
/* IN n 0 6 */
/* OBS i uint */
/* OBS x uint */
static void prog_72(uint32_t n)
{
    uint32_t i = 0U;
    uint32_t x = n;
    for (i = 0U; i < 4U; i++) {
        x -= 2U;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=72 */
static void call_72(const arg_t *v) { prog_72((uint32_t)v[0].u); }
static const prog_desc_t desc_72 = {
    72, "wrap_u32_through_zero", call_72,
    1, {PU("n", 0ULL, 6ULL)},
    2, {{"i", K_UINT, 0}, {"x", K_UINT, 0}}
};

/* 64-bit unsigned value stepped down through zero for small starts. */
/* PROG-BEGIN id=73 name=wrap_u64_down */
/* IN n 0 5 */
/* OBS i int */
/* OBS x ulong */
static void prog_73(uint64_t n)
{
    int32_t i = 0;
    uint64_t x = n;
    for (i = 0; i < 4; i++) {
        x = x - 3ULL;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=73 */
static void call_73(const arg_t *v) { prog_73((uint64_t)v[0].u); }
static const prog_desc_t desc_73 = {
    73, "wrap_u64_down", call_73,
    1, {PU("n", 0ULL, 5ULL)},
    2, {{"i", K_INT, 0}, {"x", K_ULONG, 0}}
};

/* 64-bit unsigned start anywhere, large stride, wraps for most inputs. */
/* PROG-BEGIN id=74 name=wide_u64_start */
/* IN s 0 18446744073709551615 */
/* OBS i int */
/* OBS x ulong */
static void prog_74(uint64_t s)
{
    int32_t i = 0;
    uint64_t x = s;
    for (i = 0; i < 4; i++) {
        x += 0x4000000000000001ULL;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=74 */
static void call_74(const arg_t *v) { prog_74((uint64_t)v[0].u); }
static const prog_desc_t desc_74 = {
    74, "wide_u64_start", call_74,
    1, {PU("s", 0ULL, 18446744073709551615ULL)},
    2, {{"i", K_INT, 0}, {"x", K_ULONG, 0}}
};

/* 16-bit unsigned loop counter that wraps before the exit value. */
/* PROG-BEGIN id=75 name=wrap_u16_counter */
/* IN s 65526 65535 */
/* OBS i uint */
/* OBS c int */
static void prog_75(uint16_t s)
{
    uint16_t i = s;
    int32_t c = 0;
    while (i != 4) {
        i++;
        c++;
        SNAP(1, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, c);
}
/* PROG-END id=75 */
static void call_75(const arg_t *v) { prog_75((uint16_t)v[0].u); }
static const prog_desc_t desc_75 = {
    75, "wrap_u16_counter", call_75,
    1, {PU("s", 65526ULL, 65535ULL)},
    2, {{"i", K_UINT, 0}, {"c", K_INT, 0}}
};

/* 32-bit unsigned loop counter that wraps before the exit value. */
/* PROG-BEGIN id=76 name=wrap_u32_counter */
/* IN s 4294967290 4294967295 */
/* OBS i uint */
/* OBS c int */
static void prog_76(uint32_t s)
{
    uint32_t i = s;
    int32_t c = 0;
    while (i != 3U) {
        i++;
        c++;
        SNAP(1, i);
        SNAP(2, c);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, c);
}
/* PROG-END id=76 */
static void call_76(const arg_t *v) { prog_76((uint32_t)v[0].u); }
static const prog_desc_t desc_76 = {
    76, "wrap_u32_counter", call_76,
    1, {PU("s", 4294967290ULL, 4294967295ULL)},
    2, {{"i", K_UINT, 0}, {"c", K_INT, 0}}
};

/* int8_t accumulator assigned from a wider sum through a cast. */
/* PROG-BEGIN id=77 name=narrow_i8_acc */
/* IN n 0 10 */
/* OBS i int */
/* OBS acc int */
static void prog_77(int32_t n)
{
    int32_t i = 0;
    int8_t acc = 0;
    for (i = 0; i < n; i++) {
        acc = (int8_t)(acc + 50);
        SNAP(1, acc);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, acc);
}
/* PROG-END id=77 */
static void call_77(const arg_t *v) { prog_77((int32_t)v[0].i); }
static const prog_desc_t desc_77 = {
    77, "narrow_i8_acc", call_77,
    1, {PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"acc", K_INT, 0}}
};

/* Implicit narrowing in compound and plain assignments. */
/* PROG-BEGIN id=78 name=narrow_implicit */
/* IN n 0 10 */
/* OBS i int */
/* OBS a int */
/* OBS b uint */
static void prog_78(int32_t n)
{
    int32_t i = 0;
    int8_t a = -100;
    uint8_t b = 0;
    for (i = 0; i < n; i++) {
        a += 45;
        b = b + 100;
        SNAP(1, a);
        SNAP(2, b);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, a);
    OBSERVE(2, b);
}
/* PROG-END id=78 */
static void call_78(const arg_t *v) { prog_78((int32_t)v[0].i); }
static const prog_desc_t desc_78 = {
    78, "narrow_implicit", call_78,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"a", K_INT, 0}, {"b", K_UINT, 0}}
};

/* int16_t assigned from a 32-bit product. */
/* PROG-BEGIN id=79 name=narrow_i16_from_i32 */
/* IN n 0 12 */
/* OBS i int */
/* OBS w int */
/* OBS acc int */
static void prog_79(int32_t n)
{
    int32_t i = 0;
    int32_t w = 0;
    int16_t acc = 0;
    for (i = 0; i < n; i++) {
        w += 5000;
        acc = (int16_t)(w * 3);
        SNAP(1, acc);
        SNAP(2, w);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, w);
    OBSERVE(2, acc);
}
/* PROG-END id=79 */
static void call_79(const arg_t *v) { prog_79((int32_t)v[0].i); }
static const prog_desc_t desc_79 = {
    79, "narrow_i16_from_i32", call_79,
    1, {PS("n", 0LL, 12LL)},
    3, {{"i", K_INT, 0}, {"w", K_INT, 0}, {"acc", K_INT, 0}}
};

/* uint8_t assigned from a possibly negative 32-bit expression. */
/* PROG-BEGIN id=80 name=narrow_u8_from_expr */
/* IN n 0 10 */
/* IN m -3 3 */
/* OBS i int */
/* OBS acc uint */
static void prog_80(int32_t n, int32_t m)
{
    int32_t i = 0;
    uint8_t acc = 0;
    for (i = 0; i < n; i++) {
        acc = (uint8_t)(i * 37 + m);
        SNAP(1, acc);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, acc);
}
/* PROG-END id=80 */
static void call_80(const arg_t *v) { prog_80((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_80 = {
    80, "narrow_u8_from_expr", call_80,
    2, {PS("n", 0LL, 10LL), PS("m", -3LL, 3LL)},
    2, {{"i", K_INT, 0}, {"acc", K_UINT, 0}}
};

/* int16_t accumulator plus a growing 32-bit delta. */
/* PROG-BEGIN id=81 name=narrow_i16_plus_wide */
/* IN n 0 8 */
/* OBS i int */
/* OBS d int */
/* OBS s int */
static void prog_81(int32_t n)
{
    int32_t i = 0;
    int32_t d = 1000;
    int16_t s = 30000;
    for (i = 0; i < n; i++) {
        s = (int16_t)(s + d);
        d += 500;
        SNAP(1, s);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, d);
    OBSERVE(2, s);
}
/* PROG-END id=81 */
static void call_81(const arg_t *v) { prog_81((int32_t)v[0].i); }
static const prog_desc_t desc_81 = {
    81, "narrow_i16_plus_wide", call_81,
    1, {PS("n", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"d", K_INT, 0}, {"s", K_INT, 0}}
};

/* Counters reaching INT32_MAX and INT32_MIN exactly, no overflow. */
/* PROG-BEGIN id=82 name=near_i32_limits */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_82(int32_t n)
{
    int32_t i = 0;
    int32_t x = 2147483647 - n;
    int32_t y = (-2147483647 - 1) + n;
    for (i = 0; i < n; i++) {
        x++;
        y--;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=82 */
static void call_82(const arg_t *v) { prog_82((int32_t)v[0].i); }
static const prog_desc_t desc_82 = {
    82, "near_i32_limits", call_82,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Counters reaching INT64_MAX and INT64_MIN exactly, no overflow. */
/* PROG-BEGIN id=83 name=near_i64_limits */
/* IN n 0 8 */
/* OBS i int */
/* OBS x long */
/* OBS y long */
static void prog_83(int32_t n)
{
    int32_t i = 0;
    int64_t x = 9223372036854775807LL - n;
    int64_t y = (-9223372036854775807LL - 1) + n;
    for (i = 0; i < n; i++) {
        x += 1LL;
        y -= 1LL;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=83 */
static void call_83(const arg_t *v) { prog_83((int32_t)v[0].i); }
static const prog_desc_t desc_83 = {
    83, "near_i64_limits", call_83,
    1, {PS("n", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"x", K_LONG, 0}, {"y", K_LONG, 0}}
};

/* int8_t loop counter that stops at 127 at most. */
/* PROG-BEGIN id=84 name=i8_counter_to_max */
/* IN n 118 127 */
/* OBS i int */
/* OBS c int */
static void prog_84(int8_t n)
{
    int8_t i = 118;
    int32_t c = 0;
    for (i = 118; i < n; i++) {
        c += 2;
        SNAP(1, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, c);
}
/* PROG-END id=84 */
static void call_84(const arg_t *v) { prog_84((int8_t)v[0].i); }
static const prog_desc_t desc_84 = {
    84, "i8_counter_to_max", call_84,
    1, {PS("n", 118LL, 127LL)},
    2, {{"i", K_INT, 0}, {"c", K_INT, 0}}
};

/* Unsigned multiplications that wrap (32 and 64 bits). */
/* PROG-BEGIN id=85 name=u32_mul_wrap */
/* IN n 0 12 */
/* OBS i int */
/* OBS x uint */
/* OBS y ulong */
static void prog_85(int32_t n)
{
    int32_t i = 0;
    uint32_t x = 3U;
    uint64_t y = 1ULL;
    for (i = 0; i < n; i++) {
        x = x * 5U + 1U;
        y *= 1000003ULL;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=85 */
static void call_85(const arg_t *v) { prog_85((int32_t)v[0].i); }
static const prog_desc_t desc_85 = {
    85, "u32_mul_wrap", call_85,
    1, {PS("n", 0LL, 12LL)},
    3, {{"i", K_INT, 0}, {"x", K_UINT, 0}, {"y", K_ULONG, 0}}
};

/* 16-bit unsigned square computed in 32 bits, then narrowed. */
/* PROG-BEGIN id=86 name=u16_square_wrap */
/* IN n 0 8 */
/* OBS i int */
/* OBS x uint */
static void prog_86(int32_t n)
{
    int32_t i = 0;
    uint16_t x = 251;
    for (i = 0; i < n; i++) {
        x = (uint16_t)((uint32_t)x * (uint32_t)x);
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=86 */
static void call_86(const arg_t *v) { prog_86((int32_t)v[0].i); }
static const prog_desc_t desc_86 = {
    86, "u16_square_wrap", call_86,
    1, {PS("n", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"x", K_UINT, 0}}
};

/* ========================================================================
   Group G: non-affine updates mixed with affine ones
   ======================================================================== */

/* x = x * 2 next to an affine variable. */
/* PROG-BEGIN id=87 name=na_double */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_87(int32_t n)
{
    int32_t i = 0;
    int32_t x = 1;
    int32_t y = 0;
    for (i = 0; i < n; i++) {
        x = x * 2;
        y += 1;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=87 */
static void call_87(const arg_t *v) { prog_87((int32_t)v[0].i); }
static const prog_desc_t desc_87 = {
    87, "na_double", call_87,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* x = x * x next to an affine variable. */
/* PROG-BEGIN id=88 name=na_square */
/* IN n 0 4 */
/* OBS i int */
/* OBS x int */
/* OBS z int */
static void prog_88(int32_t n)
{
    int32_t i = 0;
    int32_t x = 2;
    int32_t z = 0;
    for (i = 0; i < n; i++) {
        x = x * x;
        z -= 2;
        SNAP(1, x);
        SNAP(2, z);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, z);
}
/* PROG-END id=88 */
static void call_88(const arg_t *v) { prog_88((int32_t)v[0].i); }
static const prog_desc_t desc_88 = {
    88, "na_square", call_88,
    1, {PS("n", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"z", K_INT, 0}}
};

/* x = x / 2 until zero, with an affine iteration counter. */
/* PROG-BEGIN id=89 name=na_halve */
/* IN n 0 40 */
/* OBS i int */
/* OBS x int */
static void prog_89(int32_t n)
{
    int32_t i = 0;
    int32_t x = n;
    while (x > 0) {
        x = x / 2;
        i++;
        SNAP(1, x);
        SNAP(2, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=89 */
static void call_89(const arg_t *v) { prog_89((int32_t)v[0].i); }
static const prog_desc_t desc_89 = {
    89, "na_halve", call_89,
    1, {PS("n", 0LL, 40LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* x ^= 1 and an accumulator of it. */
/* PROG-BEGIN id=90 name=na_xor */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_90(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < n; i++) {
        x ^= 1;
        y += x;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=90 */
static void call_90(const arg_t *v) { prog_90((int32_t)v[0].i); }
static const prog_desc_t desc_90 = {
    90, "na_xor", call_90,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Copies between tracked variables. */
/* PROG-BEGIN id=91 name=na_copy */
/* IN n 0 8 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_91(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t z = 0;
    for (i = 0; i < n; i++) {
        y += 2;
        x = y;
        z = x + 1;
        SNAP(1, x);
        SNAP(2, z);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, z);
}
/* PROG-END id=91 */
static void call_91(const arg_t *v) { prog_91((int32_t)v[0].i); }
static const prog_desc_t desc_91 = {
    91, "na_copy", call_91,
    1, {PS("n", 0LL, 8LL)},
    4, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"z", K_INT, 0}}
};

/* Swap of two variables through a temporary, plus an increment. */
/* PROG-BEGIN id=92 name=na_swap */
/* IN n 0 9 */
/* OBS i int */
/* OBS a int */
/* OBS b int */
/* OBS t int */
static void prog_92(int32_t n)
{
    int32_t i = 0;
    int32_t a = 1;
    int32_t b = 10;
    int32_t t = 0;
    for (i = 0; i < n; i++) {
        t = a;
        a = b;
        b = t;
        a += 1;
        SNAP(1, a);
        SNAP(2, b);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, a);
    OBSERVE(2, b);
    OBSERVE(3, t);
}
/* PROG-END id=92 */
static void call_92(const arg_t *v) { prog_92((int32_t)v[0].i); }
static const prog_desc_t desc_92 = {
    92, "na_swap", call_92,
    1, {PS("n", 0LL, 9LL)},
    4, {{"i", K_INT, 0}, {"a", K_INT, 0}, {"b", K_INT, 0}, {"t", K_INT, 0}}
};

/* Modulo mixed with the counter. */
/* PROG-BEGIN id=93 name=na_mod */
/* IN n 0 12 */
/* OBS i int */
/* OBS x int */
static void prog_93(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        x = x % 7 + i;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=93 */
static void call_93(const arg_t *v) { prog_93((int32_t)v[0].i); }
static const prog_desc_t desc_93 = {
    93, "na_mod", call_93,
    1, {PS("n", 0LL, 12LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Shifts of unsigned values next to an affine variable. */
/* PROG-BEGIN id=94 name=na_shift */
/* IN n 0 10 */
/* OBS i int */
/* OBS x uint */
/* OBS y uint */
/* OBS z int */
static void prog_94(int32_t n)
{
    int32_t i = 0;
    uint32_t x = 1U;
    uint32_t y = 0x80000000U;
    int32_t z = 0;
    for (i = 0; i < n; i++) {
        x = x << 1;
        y = y >> 1;
        z++;
        SNAP(1, x);
        SNAP(2, y);
        SNAP(3, z);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, z);
}
/* PROG-END id=94 */
static void call_94(const arg_t *v) { prog_94((int32_t)v[0].i); }
static const prog_desc_t desc_94 = {
    94, "na_shift", call_94,
    1, {PS("n", 0LL, 10LL)},
    4, {{"i", K_INT, 0}, {"x", K_UINT, 0}, {"y", K_UINT, 0}, {"z", K_INT, 0}}
};

/* Product of an affine variable and the counter. */
/* PROG-BEGIN id=95 name=na_var_product */
/* IN n 0 8 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_95(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < n; i++) {
        y += 3;
        x = y * i;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=95 */
static void call_95(const arg_t *v) { prog_95((int32_t)v[0].i); }
static const prog_desc_t desc_95 = {
    95, "na_var_product", call_95,
    1, {PS("n", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Fibonacci recurrence. */
/* PROG-BEGIN id=96 name=na_fib */
/* IN n 0 20 */
/* OBS i int */
/* OBS a int */
/* OBS b int */
/* OBS t int */
static void prog_96(int32_t n)
{
    int32_t i = 0;
    int32_t a = 0;
    int32_t b = 1;
    int32_t t = 0;
    for (i = 0; i < n; i++) {
        t = a + b;
        a = b;
        b = t;
        SNAP(1, a);
        SNAP(2, b);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, a);
    OBSERVE(2, b);
    OBSERVE(3, t);
}
/* PROG-END id=96 */
static void call_96(const arg_t *v) { prog_96((int32_t)v[0].i); }
static const prog_desc_t desc_96 = {
    96, "na_fib", call_96,
    1, {PS("n", 0LL, 20LL)},
    4, {{"i", K_INT, 0}, {"a", K_INT, 0}, {"b", K_INT, 0}, {"t", K_INT, 0}}
};

/* Bitwise or / and of the counter. */
/* PROG-BEGIN id=97 name=na_bitops */
/* IN n 0 12 */
/* OBS i int */
/* OBS m int */
/* OBS k int */
static void prog_97(int32_t n)
{
    int32_t i = 0;
    int32_t m = 0;
    int32_t k = 0;
    for (i = 0; i < n; i++) {
        m = m | i;
        k = i & 3;
        SNAP(1, m);
        SNAP(2, k);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, m);
    OBSERVE(2, k);
}
/* PROG-END id=97 */
static void call_97(const arg_t *v) { prog_97((int32_t)v[0].i); }
static const prog_desc_t desc_97 = {
    97, "na_bitops", call_97,
    1, {PS("n", 0LL, 12LL)},
    3, {{"i", K_INT, 0}, {"m", K_INT, 0}, {"k", K_INT, 0}}
};

/* Truncating division of a possibly negative value, then an affine step. */
/* PROG-BEGIN id=98 name=na_div_neg */
/* IN n -20 20 */
/* OBS i int */
/* OBS x int */
static void prog_98(int32_t n)
{
    int32_t i = 0;
    int32_t x = n;
    for (i = 0; i < 4; i++) {
        x = x / 3 - 1;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=98 */
static void call_98(const arg_t *v) { prog_98((int32_t)v[0].i); }
static const prog_desc_t desc_98 = {
    98, "na_div_neg", call_98,
    1, {PS("n", -20LL, 20LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* A chain of copies that closes into an affine recurrence. */
/* PROG-BEGIN id=99 name=na_copy_chain */
/* IN n 0 8 */
/* OBS i int */
/* OBS a int */
/* OBS b int */
/* OBS c int */
static void prog_99(int32_t n)
{
    int32_t i = 0;
    int32_t a = 0;
    int32_t b = 0;
    int32_t c = 0;
    for (i = 0; i < n; i++) {
        a += 1;
        b = a;
        c = b;
        a = c + 2;
        SNAP(1, a);
        SNAP(2, b);
        SNAP(3, c);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, a);
    OBSERVE(2, b);
    OBSERVE(3, c);
}
/* PROG-END id=99 */
static void call_99(const arg_t *v) { prog_99((int32_t)v[0].i); }
static const prog_desc_t desc_99 = {
    99, "na_copy_chain", call_99,
    1, {PS("n", 0LL, 8LL)},
    4, {{"i", K_INT, 0}, {"a", K_INT, 0}, {"b", K_INT, 0}, {"c", K_INT, 0}}
};

/* ========================================================================
   Group H: self-referential updates and translated operators
   ======================================================================== */

/* x = x + k and y = y - k from an input start. */
/* PROG-BEGIN id=100 name=self_plus_minus_k */
/* IN s -5 5 */
/* IN n 0 6 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_100(int32_t s, int32_t n)
{
    int32_t i = 0;
    int32_t x = s;
    int32_t y = s;
    for (i = 0; i < n; i++) {
        x = x + 7;
        y = y - 7;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=100 */
static void call_100(const arg_t *v) { prog_100((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_100 = {
    100, "self_plus_minus_k", call_100,
    2, {PS("s", -5LL, 5LL), PS("n", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* x = k - x (alternates between two values). */
/* PROG-BEGIN id=101 name=self_k_minus_x */
/* IN s -4 4 */
/* IN n 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_101(int32_t s, int32_t n)
{
    int32_t i = 0;
    int32_t x = s;
    for (i = 0; i < n; i++) {
        x = 10 - x;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=101 */
static void call_101(const arg_t *v) { prog_101((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_101 = {
    101, "self_k_minus_x", call_101,
    2, {PS("s", -4LL, 4LL), PS("n", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* x = -x. */
/* PROG-BEGIN id=102 name=self_negate */
/* IN s -5 5 */
/* IN n 0 5 */
/* OBS i int */
/* OBS x int */
static void prog_102(int32_t s, int32_t n)
{
    int32_t i = 0;
    int32_t x = s;
    for (i = 0; i < n; i++) {
        x = -x;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=102 */
static void call_102(const arg_t *v) { prog_102((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_102 = {
    102, "self_negate", call_102,
    2, {PS("s", -5LL, 5LL), PS("n", 0LL, 5LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* x = 2 * x + 1 (geometric). */
/* PROG-BEGIN id=103 name=self_2x_plus_1 */
/* IN s -3 3 */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
static void prog_103(int32_t s, int32_t n)
{
    int32_t i = 0;
    int32_t x = s;
    for (i = 0; i < n; i++) {
        x = 2 * x + 1;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=103 */
static void call_103(const arg_t *v) { prog_103((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_103 = {
    103, "self_2x_plus_1", call_103,
    2, {PS("s", -3LL, 3LL), PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* x = x + y where y is affine in the counter. */
/* PROG-BEGIN id=104 name=self_plus_affine */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_104(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < n; i++) {
        y += 2;
        x = x + y;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=104 */
static void call_104(const arg_t *v) { prog_104((int32_t)v[0].i); }
static const prog_desc_t desc_104 = {
    104, "self_plus_affine", call_104,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* x = x + i - 1. */
/* PROG-BEGIN id=105 name=self_plus_counter */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
static void prog_105(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        x = x + i - 1;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=105 */
static void call_105(const arg_t *v) { prog_105((int32_t)v[0].i); }
static const prog_desc_t desc_105 = {
    105, "self_plus_counter", call_105,
    1, {PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Nested unary minus and subtraction on the variable itself. */
/* PROG-BEGIN id=106 name=self_compound */
/* IN n 0 9 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_106(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 1;
    for (i = 0; i < n; i++) {
        x = 3 - (x + 1);
        y = -(y - 4);
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=106 */
static void call_106(const arg_t *v) { prog_106((int32_t)v[0].i); }
static const prog_desc_t desc_106 = {
    106, "self_compound", call_106,
    1, {PS("n", 0LL, 9LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Variables recomputed as scaled functions of the counter. */
/* PROG-BEGIN id=107 name=affine_scaled */
/* IN n 0 10 */
/* OBS i int */
/* OBS z int */
/* OBS w int */
/* OBS v int */
static void prog_107(int32_t n)
{
    int32_t i = 0;
    int32_t z = 0;
    int32_t w = 0;
    int32_t v = 0;
    for (i = 0; i < n; i++) {
        z = 4 * i + 3;
        w = (i - 2) * -5;
        v = -z + w;
        SNAP(1, z);
        SNAP(2, w);
        SNAP(3, v);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, z);
    OBSERVE(2, w);
    OBSERVE(3, v);
}
/* PROG-END id=107 */
static void call_107(const arg_t *v) { prog_107((int32_t)v[0].i); }
static const prog_desc_t desc_107 = {
    107, "affine_scaled", call_107,
    1, {PS("n", 0LL, 10LL)},
    4, {{"i", K_INT, 0}, {"z", K_INT, 0}, {"w", K_INT, 0}, {"v", K_INT, 0}}
};

/* x = x + x. */
/* PROG-BEGIN id=108 name=self_x_plus_x */
/* IN s -3 3 */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
static void prog_108(int32_t s, int32_t n)
{
    int32_t i = 0;
    int32_t x = s;
    for (i = 0; i < n; i++) {
        x = x + x;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=108 */
static void call_108(const arg_t *v) { prog_108((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_108 = {
    108, "self_x_plus_x", call_108,
    2, {PS("s", -3LL, 3LL), PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Multiplications by 1, 0 and -1. */
/* PROG-BEGIN id=109 name=self_mul_consts */
/* IN n 0 8 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_109(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 9;
    int32_t z = 3;
    for (i = 0; i < n; i++) {
        x = x * 1;
        x += 2;
        y = y * 0 + i;
        z = z * -1;
        SNAP(1, x);
        SNAP(2, y);
        SNAP(3, z);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, z);
}
/* PROG-END id=109 */
static void call_109(const arg_t *v) { prog_109((int32_t)v[0].i); }
static const prog_desc_t desc_109 = {
    109, "self_mul_consts", call_109,
    1, {PS("n", 0LL, 8LL)},
    4, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"z", K_INT, 0}}
};

/* Casts of affine expressions, some of which truncate or wrap. */
/* PROG-BEGIN id=110 name=cast_chain */
/* IN n 0 10 */
/* OBS i int */
/* OBS c int */
/* OBS l long */
/* OBS u uint */
static void prog_110(int32_t n)
{
    int32_t i = 0;
    int32_t c = 0;
    int64_t l = 0LL;
    uint32_t u = 0U;
    for (i = 0; i < n; i++) {
        c = (int32_t)(int8_t)(i * 50);
        l = (int64_t)i * 3LL;
        u = (uint32_t)i + 4294967290U;
        SNAP(1, c);
        SNAP(2, l);
        SNAP(3, u);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, c);
    OBSERVE(2, l);
    OBSERVE(3, u);
}
/* PROG-END id=110 */
static void call_110(const arg_t *v) { prog_110((int32_t)v[0].i); }
static const prog_desc_t desc_110 = {
    110, "cast_chain", call_110,
    1, {PS("n", 0LL, 10LL)},
    4, {{"i", K_INT, 0}, {"c", K_INT, 0}, {"l", K_LONG, 0}, {"u", K_UINT, 0}}
};

/* Self-referential updates through narrowing casts. */
/* PROG-BEGIN id=111 name=cast_self */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
/* OBS u uint */
static void prog_111(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    uint32_t u = 0U;
    for (i = 0; i < n; i++) {
        x = (int32_t)(int16_t)(x + 9000);
        u = (uint32_t)(uint8_t)(u + 100U);
        SNAP(1, x);
        SNAP(2, u);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, u);
}
/* PROG-END id=111 */
static void call_111(const arg_t *v) { prog_111((int32_t)v[0].i); }
static const prog_desc_t desc_111 = {
    111, "cast_self", call_111,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"u", K_UINT, 0}}
};

/* x = x - y with y itself decreasing. */
/* PROG-BEGIN id=112 name=self_minus_var */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_112(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 3;
    for (i = 0; i < n; i++) {
        x = x - y;
        y -= 1;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=112 */
static void call_112(const arg_t *v) { prog_112((int32_t)v[0].i); }
static const prog_desc_t desc_112 = {
    112, "self_minus_var", call_112,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Several updates of the same variable in one iteration. */
/* PROG-BEGIN id=113 name=self_several_updates */
/* IN n 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_113(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        x = x + 5;
        SNAP(1, x);
        x = x - 2;
        SNAP(2, x);
        x = x + i;
        SNAP(3, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=113 */
static void call_113(const arg_t *v) { prog_113((int32_t)v[0].i); }
static const prog_desc_t desc_113 = {
    113, "self_several_updates", call_113,
    1, {PS("n", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* 64-bit accumulator fed by 32-bit affine variables through casts. */
/* PROG-BEGIN id=114 name=widen_to_i64 */
/* IN n 0 10 */
/* OBS i int */
/* OBS k int */
/* OBS l long */
/* OBS m long */
static void prog_114(int32_t n)
{
    int32_t i = 0;
    int32_t k = 2000000000;
    int64_t l = 0LL;
    int64_t m = 0LL;
    for (i = 0; i < n; i++) {
        l = l + (int64_t)k;
        m = (int64_t)k * 4LL + (int64_t)i;
        k = k - 3;
        SNAP(1, l);
        SNAP(2, m);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, k);
    OBSERVE(2, l);
    OBSERVE(3, m);
}
/* PROG-END id=114 */
static void call_114(const arg_t *v) { prog_114((int32_t)v[0].i); }
static const prog_desc_t desc_114 = {
    114, "widen_to_i64", call_114,
    1, {PS("n", 0LL, 10LL)},
    4, {{"i", K_INT, 0}, {"k", K_INT, 0}, {"l", K_LONG, 0}, {"m", K_LONG, 0}}
};

/* ========================================================================
   Group I: guards that bound the loop counter
   ======================================================================== */

/* if (x < 10) on a variable with a positive slope. */
/* PROG-BEGIN id=115 name=guard_lt */
/* IN n 0 12 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_115(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < n; i++) {
        x += 3;
        if (x < 10) {
            y++;
            SNAP(1, i);
        }
        SNAP(2, x);
        SNAP(3, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=115 */
static void call_115(const arg_t *v) { prog_115((int32_t)v[0].i); }
static const prog_desc_t desc_115 = {
    115, "guard_lt", call_115,
    1, {PS("n", 0LL, 12LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* if (x >= lo && x <= hi) with input bounds. */
/* PROG-BEGIN id=116 name=guard_range */
/* IN lo 0 6 */
/* IN hi 4 10 */
/* OBS i int */
/* OBS x int */
/* OBS c int */
static void prog_116(int32_t lo, int32_t hi)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t c = 0;
    for (i = 0; i < 8; i++) {
        x += 2;
        if (x >= lo && x <= hi) {
            c++;
            SNAP(1, x);
            SNAP(2, i);
        }
    }
    SNAP(3, c);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, c);
}
/* PROG-END id=116 */
static void call_116(const arg_t *v) { prog_116((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_116 = {
    116, "guard_range", call_116,
    2, {PS("lo", 0LL, 6LL), PS("hi", 4LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"c", K_INT, 0}}
};

/* Equality test on an affine variable. */
/* PROG-BEGIN id=117 name=guard_eq */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
/* OBS h int */
static void prog_117(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t h = -1;
    for (i = 0; i < n; i++) {
        x += 4;
        if (x == 12) {
            h = i;
            SNAP(1, i);
        }
        SNAP(2, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, h);
}
/* PROG-END id=117 */
static void call_117(const arg_t *v) { prog_117((int32_t)v[0].i); }
static const prog_desc_t desc_117 = {
    117, "guard_eq", call_117,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"h", K_INT, 0}}
};

/* Guard on a variable with a negative slope. */
/* PROG-BEGIN id=118 name=guard_neg_slope */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
/* OBS c int */
static void prog_118(int32_t n)
{
    int32_t i = 0;
    int32_t x = 50;
    int32_t c = 0;
    for (i = 0; i < n; i++) {
        x -= 4;
        if (x > 20) {
            c++;
            SNAP(1, x);
            SNAP(2, i);
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, c);
}
/* PROG-END id=118 */
static void call_118(const arg_t *v) { prog_118((int32_t)v[0].i); }
static const prog_desc_t desc_118 = {
    118, "guard_neg_slope", call_118,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"c", K_INT, 0}}
};

/* Loop condition on a variable with a negative slope. */
/* PROG-BEGIN id=119 name=guard_loop_neg_slope */
/* IN n 0 40 */
/* OBS i int */
/* OBS x int */
static void prog_119(int32_t n)
{
    int32_t i = 0;
    int32_t x = 50;
    while (x > n) {
        x -= 4;
        i++;
        SNAP(1, i);
        SNAP(2, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=119 */
static void call_119(const arg_t *v) { prog_119((int32_t)v[0].i); }
static const prog_desc_t desc_119 = {
    119, "guard_loop_neg_slope", call_119,
    1, {PS("n", 0LL, 40LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Guards inside nested loops, on inner and on mixed variables. */
/* PROG-BEGIN id=120 name=guard_nested */
/* IN n 0 4 */
/* IN m 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS k int */
/* OBS c int */
/* OBS d int */
static void prog_120(int32_t n, int32_t m)
{
    int32_t i = 0;
    int32_t j = 0;
    int32_t k = 0;
    int32_t c = 0;
    int32_t d = 0;
    for (i = 0; i < n; i++) {
        k = 0;
        for (j = 0; j < m; j++) {
            k += 2;
            if (k < 6) {
                c++;
                SNAP(1, j);
            }
            if (j + i == 3) {
                d++;
                SNAP(2, i);
            }
            SNAP(3, k);
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, k);
    OBSERVE(3, c);
    OBSERVE(4, d);
}
/* PROG-END id=120 */
static void call_120(const arg_t *v) { prog_120((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_120 = {
    120, "guard_nested", call_120,
    2, {PS("n", 0LL, 4LL), PS("m", 0LL, 4LL)},
    5, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"k", K_INT, 0}, {"c", K_INT, 0}, {"d", K_INT, 0}}
};

/* Loop condition on a derived variable, counter bounded through it. */
/* PROG-BEGIN id=121 name=guard_derived_exit */
/* IN n 0 20 */
/* OBS i int */
/* OBS x int */
static void prog_121(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    while (x < n) {
        x += 3;
        i++;
        SNAP(1, i);
        SNAP(2, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=121 */
static void call_121(const arg_t *v) { prog_121((int32_t)v[0].i); }
static const prog_desc_t desc_121 = {
    121, "guard_derived_exit", call_121,
    1, {PS("n", 0LL, 20LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Loop left through a disequality on a stride-3 variable. */
/* PROG-BEGIN id=122 name=guard_ne_exit */
/* IN n 0 8 */
/* OBS i int */
/* OBS x int */
static void prog_122(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (x = 0; x != 3 * n; x += 3) {
        i++;
        SNAP(1, x);
        SNAP(2, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=122 */
static void call_122(const arg_t *v) { prog_122((int32_t)v[0].i); }
static const prog_desc_t desc_122 = {
    122, "guard_ne_exit", call_122,
    1, {PS("n", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Equality test on a stepping pointer. */
/* PROG-BEGIN id=123 name=guard_ptr_eq */
/* IN n 0 8 */
/* OBS i int */
/* OBS h int */
/* OBS p ofs a */
static void prog_123(int32_t n)
{
    uint16_t a[8] = {0};
    uint16_t *p = a;
    int32_t i = 0;
    int32_t h = -1;
    for (i = 0; i < n; i++) {
        if (p == a + 3) {
            h = i;
            SNAP(1, i);
        }
        *p = (uint16_t)i;
        p++;
        SNAP(2, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, h);
    OBSERVE(2, p);
    OBSERVE_BASE(2, a);
}
/* PROG-END id=123 */
static void call_123(const arg_t *v) { prog_123((int32_t)v[0].i); }
static const prog_desc_t desc_123 = {
    123, "guard_ptr_eq", call_123,
    1, {PS("n", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"h", K_INT, 0}, {"p", K_OFS, "a"}}
};

/* Comparison of two affine variables. */
/* PROG-BEGIN id=124 name=guard_two_affine */
/* IN n 0 14 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
/* OBS c int */
static void prog_124(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 10;
    int32_t c = 0;
    for (i = 0; i < n; i++) {
        x += 2;
        y += 1;
        if (x < y) {
            c++;
            SNAP(1, x);
            SNAP(2, y);
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, c);
}
/* PROG-END id=124 */
static void call_124(const arg_t *v) { prog_124((int32_t)v[0].i); }
static const prog_desc_t desc_124 = {
    124, "guard_two_affine", call_124,
    1, {PS("n", 0LL, 14LL)},
    4, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"c", K_INT, 0}}
};

/* Loop condition that is a conjunction of two guards. */
/* PROG-BEGIN id=125 name=guard_compound_loop */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
static void prog_125(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    while (i < n && x < 17) {
        x += 3;
        i++;
        SNAP(1, x);
        SNAP(2, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=125 */
static void call_125(const arg_t *v) { prog_125((int32_t)v[0].i); }
static const prog_desc_t desc_125 = {
    125, "guard_compound_loop", call_125,
    1, {PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Guard on an affine variable that leaves the loop. */
/* PROG-BEGIN id=126 name=guard_break */
/* IN n 0 14 */
/* OBS i int */
/* OBS x int */
static void prog_126(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        x += 4;
        if (x >= 25) {
            break;
        }
        SNAP(1, x);
        SNAP(2, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=126 */
static void call_126(const arg_t *v) { prog_126((int32_t)v[0].i); }
static const prog_desc_t desc_126 = {
    126, "guard_break", call_126,
    1, {PS("n", 0LL, 14LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Guard on an unsigned affine variable. */
/* PROG-BEGIN id=127 name=guard_unsigned */
/* IN n 0 10 */
/* OBS i uint */
/* OBS u uint */
/* OBS c int */
static void prog_127(uint32_t n)
{
    uint32_t i = 0U;
    uint32_t u = 0U;
    int32_t c = 0;
    for (i = 0U; i < n; i++) {
        u += 5U;
        if (u > 20U) {
            c++;
            SNAP(1, u);
            SNAP(2, i);
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, u);
    OBSERVE(2, c);
}
/* PROG-END id=127 */
static void call_127(const arg_t *v) { prog_127((uint32_t)v[0].u); }
static const prog_desc_t desc_127 = {
    127, "guard_unsigned", call_127,
    1, {PU("n", 0ULL, 10ULL)},
    3, {{"i", K_UINT, 0}, {"u", K_UINT, 0}, {"c", K_INT, 0}}
};

/* Snapshots on both sides of a guard, negative slope. */
/* PROG-BEGIN id=128 name=guard_else */
/* IN n 0 12 */
/* OBS i int */
/* OBS x int */
/* OBS lo int */
/* OBS hi int */
static void prog_128(int32_t n)
{
    int32_t i = 0;
    int32_t x = 30;
    int32_t lo = 0;
    int32_t hi = 0;
    for (i = 0; i < n; i++) {
        x -= 3;
        if (x <= 12) {
            lo++;
            SNAP(1, x);
        } else {
            hi++;
            SNAP(2, x);
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, lo);
    OBSERVE(3, hi);
}
/* PROG-END id=128 */
static void call_128(const arg_t *v) { prog_128((int32_t)v[0].i); }
static const prog_desc_t desc_128 = {
    128, "guard_else", call_128,
    1, {PS("n", 0LL, 12LL)},
    4, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"lo", K_INT, 0}, {"hi", K_INT, 0}}
};

/* Guard after the loop, on its final values. */
/* PROG-BEGIN id=129 name=guard_after_loop */
/* IN n 0 10 */
/* OBS i int */
/* OBS x int */
static void prog_129(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        x += 2;
    }
    if (x > 9) {
        SNAP(1, x);
        SNAP(2, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=129 */
static void call_129(const arg_t *v) { prog_129((int32_t)v[0].i); }
static const prog_desc_t desc_129 = {
    129, "guard_after_loop", call_129,
    1, {PS("n", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Guard on a 64-bit affine variable with a large stride. */
/* PROG-BEGIN id=130 name=guard_i64 */
/* IN n 0 10 */
/* OBS i int */
/* OBS x long */
/* OBS c int */
static void prog_130(int32_t n)
{
    int32_t i = 0;
    int64_t x = 0LL;
    int32_t c = 0;
    for (i = 0; i < n; i++) {
        x += 3000000000LL;
        if (x < 10000000000LL) {
            c++;
            SNAP(1, x);
            SNAP(2, i);
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, c);
}
/* PROG-END id=130 */
static void call_130(const arg_t *v) { prog_130((int32_t)v[0].i); }
static const prog_desc_t desc_130 = {
    130, "guard_i64", call_130,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"x", K_LONG, 0}, {"c", K_INT, 0}}
};

/* ========================================================================
   Group J: writes through pointers and array elements (invalidation paths)
   ======================================================================== */

/* Address-taken variable written through a pointer in the loop. */
/* PROG-BEGIN id=131 name=inv_addr_taken */
/* IN n 0 8 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_131(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t *q = &x;
    for (i = 0; i < n; i++) {
        *q = *q + 2;
        y += 1;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=131 */
static void call_131(const arg_t *v) { prog_131((int32_t)v[0].i); }
static const prog_desc_t desc_131 = {
    131, "inv_addr_taken", call_131,
    1, {PS("n", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Pointer retargeted between two variables at each iteration. */
/* PROG-BEGIN id=132 name=inv_alternating_target */
/* IN n 0 9 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_132(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t *q = &x;
    for (i = 0; i < n; i++) {
        if (i % 2 == 0) {
            q = &x;
        } else {
            q = &y;
        }
        *q += 3;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=132 */
static void call_132(const arg_t *v) { prog_132((int32_t)v[0].i); }
static const prog_desc_t desc_132 = {
    132, "inv_alternating_target", call_132,
    1, {PS("n", 0LL, 9LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Array elements written and read with a tracked index. */
/* PROG-BEGIN id=133 name=inv_array_index */
/* IN n 0 8 */
/* OBS i int */
/* OBS s int */
static void prog_133(int32_t n)
{
    int32_t a[8] = {0};
    int32_t i = 0;
    int32_t s = 0;
    for (i = 0; i < n; i++) {
        a[i] = i * 2;
        s += a[i];
        SNAP(1, s);
        SNAP(2, i);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
}
/* PROG-END id=133 */
static void call_133(const arg_t *v) { prog_133((int32_t)v[0].i); }
static const prog_desc_t desc_133 = {
    133, "inv_array_index", call_133,
    1, {PS("n", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"s", K_INT, 0}}
};

/* Array element used as the index of another element, read and written. */
/* PROG-BEGIN id=134 name=inv_array_self_index */
/* IN n 0 8 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_134(int32_t n)
{
    int32_t a[6] = {0};
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    a[0] = 1;
    for (i = 0; i < n; i++) {
        a[a[0]] = a[a[0]] + 1;
        x = a[1];
        y = a[0];
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=134 */
static void call_134(const arg_t *v) { prog_134((int32_t)v[0].i); }
static const prog_desc_t desc_134 = {
    134, "inv_array_self_index", call_134,
    1, {PS("n", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Variable written both directly and through a pointer. */
/* PROG-BEGIN id=135 name=inv_mixed_direct_indirect */
/* IN n 0 8 */
/* OBS i int */
/* OBS x int */
/* OBS z int */
static void prog_135(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t z = 0;
    int32_t *q = &x;
    for (i = 0; i < n; i++) {
        x += 1;
        *q += 10;
        z += x;
        SNAP(1, x);
        SNAP(2, z);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, z);
}
/* PROG-END id=135 */
static void call_135(const arg_t *v) { prog_135((int32_t)v[0].i); }
static const prog_desc_t desc_135 = {
    135, "inv_mixed_direct_indirect", call_135,
    1, {PS("n", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"z", K_INT, 0}}
};

/* Address-taken variable written directly, only read through the pointer. */
/* PROG-BEGIN id=136 name=inv_addr_taken_read */
/* IN n 0 8 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_136(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t *q = &x;
    for (i = 0; i < n; i++) {
        x += 3;
        y = *q + 1;
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=136 */
static void call_136(const arg_t *v) { prog_136((int32_t)v[0].i); }
static const prog_desc_t desc_136 = {
    136, "inv_addr_taken_read", call_136,
    1, {PS("n", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* The loop counter is an array element. */
/* PROG-BEGIN id=137 name=inv_array_counter */
/* IN n 0 8 */
/* OBS x int */
/* OBS c int */
static void prog_137(int32_t n)
{
    int32_t a[2] = {0};
    int32_t x = 0;
    int32_t c = 0;
    while (a[0] < n) {
        a[0]++;
        x += 2;
        c = a[0];
        SNAP(1, x);
        SNAP(2, c);
    }
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, c);
}
/* PROG-END id=137 */
static void call_137(const arg_t *v) { prog_137((int32_t)v[0].i); }
static const prog_desc_t desc_137 = {
    137, "inv_array_counter", call_137,
    1, {PS("n", 0LL, 8LL)},
    2, {{"x", K_INT, 0}, {"c", K_INT, 0}}
};

/* Tracked value stored through a stepping pointer and read back. */
/* PROG-BEGIN id=138 name=inv_ptr_cell_and_var */
/* IN n 0 6 */
/* OBS i int */
/* OBS x uint */
/* OBS y uint */
/* OBS p ofs a */
static void prog_138(int32_t n)
{
    uint32_t a[6] = {0};
    uint32_t *p = a;
    uint32_t x = 0U;
    uint32_t y = 0U;
    int32_t i = 0;
    for (i = 0; i < n; i++) {
        x += 7U;
        *p = x;
        y = *p + 1U;
        p++;
        SNAP(1, y);
        SNAP(2, p);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, p);
    OBSERVE_BASE(3, a);
}
/* PROG-END id=138 */
static void call_138(const arg_t *v) { prog_138((int32_t)v[0].i); }
static const prog_desc_t desc_138 = {
    138, "inv_ptr_cell_and_var", call_138,
    1, {PS("n", 0LL, 6LL)},
    4, {{"i", K_INT, 0}, {"x", K_UINT, 0}, {"y", K_UINT, 0}, {"p", K_OFS, "a"}}
};

/* Array written with a tracked index going down. */
/* PROG-BEGIN id=139 name=inv_array_down */
/* IN n 0 8 */
/* OBS i int */
/* OBS s uint */
static void prog_139(int32_t n)
{
    uint8_t a[8] = {0};
    int32_t i = n;
    uint32_t s = 0U;
    while (i > 0) {
        i--;
        a[i] = (uint8_t)(i * 40);
        s += a[i];
        SNAP(1, i);
        SNAP(2, s);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
}
/* PROG-END id=139 */
static void call_139(const arg_t *v) { prog_139((int32_t)v[0].i); }
static const prog_desc_t desc_139 = {
    139, "inv_array_down", call_139,
    1, {PS("n", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"s", K_UINT, 0}}
};

/* Pointer first aimed at one variable, then at the variable it copies. */
/* PROG-BEGIN id=140 name=inv_ptr_retarget */
/* IN n 0 6 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_140(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 100;
    int32_t *q = &y;
    for (i = 0; i < n; i++) {
        x += 2;
        *q = x;
        if (i == 2) {
            q = &x;
        }
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=140 */
static void call_140(const arg_t *v) { prog_140((int32_t)v[0].i); }
static const prog_desc_t desc_140 = {
    140, "inv_ptr_retarget", call_140,
    1, {PS("n", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* The loop counter itself is incremented through a pointer. */
/* PROG-BEGIN id=141 name=inv_counter_via_ptr */
/* IN n 0 8 */
/* OBS i int */
/* OBS x int */
static void prog_141(int32_t n)
{
    int32_t i = 0;
    int32_t x = 0;
    int32_t *q = &i;
    while (i < n) {
        *q = *q + 1;
        x += 3;
        SNAP(1, i);
        SNAP(2, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=141 */
static void call_141(const arg_t *v) { prog_141((int32_t)v[0].i); }
static const prog_desc_t desc_141 = {
    141, "inv_counter_via_ptr", call_141,
    1, {PS("n", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Array elements accumulated in nested loops with tracked indices. */
/* PROG-BEGIN id=142 name=inv_nested_array */
/* IN n 0 3 */
/* IN m 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS t int */
static void prog_142(int32_t n, int32_t m)
{
    int32_t a[4] = {0};
    int32_t i = 0;
    int32_t j = 0;
    int32_t t = 0;
    for (i = 0; i < n; i++) {
        for (j = 0; j < m; j++) {
            a[j] += i + 1;
            t = a[j];
            SNAP(1, t);
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, t);
}
/* PROG-END id=142 */
static void call_142(const arg_t *v) { prog_142((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_142 = {
    142, "inv_nested_array", call_142,
    2, {PS("n", 0LL, 3LL), PS("m", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"t", K_INT, 0}}
};

/* a[a[0]] written while a[0] itself walks the array. */
/* PROG-BEGIN id=143 name=inv_array_index_var */
/* IN n 0 5 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_143(int32_t n)
{
    int32_t a[7] = {0};
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    a[0] = 1;
    for (i = 0; i < n; i++) {
        a[a[0]] = i + 10;
        x = a[a[0]];
        a[0] = a[0] + 1;
        y = a[0];
        SNAP(1, x);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=143 */
static void call_143(const arg_t *v) { prog_143((int32_t)v[0].i); }
static const prog_desc_t desc_143 = {
    143, "inv_array_index_var", call_143,
    1, {PS("n", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

static const prog_desc_t *const all_progs[] = {
    &desc_1, &desc_2, &desc_3, &desc_4, &desc_5, &desc_6, &desc_7,
    &desc_8, &desc_9, &desc_10, &desc_11, &desc_12, &desc_13, &desc_14,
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
    &desc_92, &desc_93, &desc_94, &desc_95, &desc_96, &desc_97, &desc_98,
    &desc_99, &desc_100, &desc_101, &desc_102, &desc_103, &desc_104, &desc_105,
    &desc_106, &desc_107, &desc_108, &desc_109, &desc_110, &desc_111, &desc_112,
    &desc_113, &desc_114, &desc_115, &desc_116, &desc_117, &desc_118, &desc_119,
    &desc_120, &desc_121, &desc_122, &desc_123, &desc_124, &desc_125, &desc_126,
    &desc_127, &desc_128, &desc_129, &desc_130, &desc_131, &desc_132, &desc_133,
    &desc_134, &desc_135, &desc_136, &desc_137, &desc_138, &desc_139, &desc_140,
    &desc_141, &desc_142, &desc_143
};

/* ========================================================================
   Driver (the only part that uses the C library)
   ======================================================================== */

#include <stdio.h>
#include <string.h>

#define MAXC 320          /* candidates per parameter */
#define TUPLE_CAP 400UL   /* largest cartesian product enumerated in full */
#define RANDOM_TUPLES 120 /* tuples drawn when the product is larger */

static int g_fail = 0;
static unsigned long g_records = 0UL;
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

static arg_t cand[MAXP][MAXC];
static int ncand[MAXP];
static int hi_index[MAXP];

/* Adds the value with two's complement pattern bits unless already there. */
static void add_cand(int k, unsigned long long bits)
{
    int j;
    if (ncand[k] >= MAXC) {
        return;
    }
    for (j = 0; j < ncand[k]; j++) {
        if (cand[k][j].u == bits) {
            return;
        }
    }
    cand[k][ncand[k]].u = bits;
    cand[k][ncand[k]].i = to_ll(bits);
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

/* The printed value of slot j holding the raw converted value raw: the
   value itself, or the byte offset for an ofs slot. Checks the kind. */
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
