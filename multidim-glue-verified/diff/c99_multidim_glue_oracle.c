/* Real C99 ground-truth oracle for the verification of the Eva "multidim"
   abstract domain of Frama-C (-eva-domains multidim).

   Purpose
   -------
   This file holds 153 small, strictly UB-free C99 programs over local
   arrays, structs and unions, and a driver that runs each of them on
   concrete inputs taken from declared input ranges. The multidim domain
   abstracts arrays as symbolic segmentations (a[0..i-1], a[i], a[i+1..N-1])
   and structs field by field; the programs exercise exactly that. For every
   concrete run the driver prints the value of the snapshotted scalar locals
   each time a snapshot point is executed, and the final value of every
   observed local. A differential probe analyzes the same program text with
   the verified core and with live Frama-C, starting from the declared input
   ranges, and checks that every value printed here lies in the abstract
   value inferred at the same program point.

   Observed values are always scalar locals. Memory is observed by copying
   it into an observed local first, "x = a[k]; SNAP(3, x);": the read a[k]
   is the question the domain under test answers.

   The marker and output contract is the one of the gauges oracle
   (gauges-verified/diff/c99_gauges_oracle.c, section 1.4 of
   docs/PLAN_GAUGES_VERIFIED.md), so that the same probe machinery can read
   both files. The macros, the table types and the driver are the ones of
   that file, unchanged. The differences are listed under "Differences from
   the gauges oracle" below.

   Build contract: gcc and clang, -std=c99 -O2 / -O0 -Wall -Wextra -Werror;
   the four binaries print byte-identical output, and the file runs clean
   under -fsanitize=address,undefined with both compilers. No arguments, no
   input, no environment dependence, no pointer value printed. <stdint.h> is
   included first, for the fixed-width type names used by the bodies;
   <stdio.h> and <string.h> are included only by the driver, after the last
   program.

   Program grammar (everything a probe needs is between the markers)
   -----------------------------------------------------------------
     / * TYPES-BEGIN id=<n> * /            only when the program needs types
     <struct and union declarations>
     / * TYPES-END id=<n> * /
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
   its line, starting in column 1 for the TYPES-BEGIN, TYPES-END, PROG-BEGIN,
   IN, OBS and PROG-END lines and indented by four spaces for the EPILOGUE
   line. The function header is on one line, the opening brace alone on the
   next line.)

   - Ids are consecutive from 1. Every program has at least one parameter
     and at least one observed local. The name starts with the family:
     seg_ (segmented one-dimensional loops), md_ (2D and 3D arrays), aos_
     (arrays of structs, structs holding arrays), disj_ (discriminated
     structs), pun_ (unions and type punning), part_ (partial overwrites),
     ptr_ (pointers into arrays).
   - TYPES block: the struct and union types of program <n>, at file scope,
     immediately before its PROG-BEGIN line (so a reader that only looks
     between PROG-BEGIN and PROG-END is not disturbed). Every tag starts
     with p<n>_ and is used by program <n> only. The declarations use the
     <stdint.h> integer types, arrays of constant size, and earlier types of
     the same block; no bitfield, no flexible array member, no typedef. A
     program without struct or union has no TYPES block.
   - IN: <lo> and <hi> are decimal integers, the inclusive range of the
     parameter. Every value of the range is representable in the parameter
     type. Parameters have a fixed-width integer type; they are never
     assigned, never observed, and their address is never taken.
   - OBS: <name> is a scalar integer local of the function (never a
     parameter, an array, a struct or a pointer). <kind> is one of
       int          int8_t, int16_t or int32_t
       uint         uint8_t, uint16_t or uint32_t
       long         int64_t
       ulong        uint64_t
     (the kind "ofs" of the gauges oracle is not used here).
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
     EPILOGUE comment stands.
   - The lines call_<n> and desc_<n> that follow each PROG-END belong to the
     driver (typed call thunk, and the table row repeating the IN and OBS
     lines).

   The macros are plain assignments to file-scope objects, without any call
   and without the & operator, so that a probe may also analyze a whole
   function with the macros in place: they never make a local address-taken.
   A probe will normally replace SNAP by its own instrumentation and cut the
   function at the EPILOGUE comment.

   Analyzable subset used by the bodies
   ------------------------------------
   - Locals only: no global is read or written by a body. A body depends on
     nothing at file scope but <stdint.h> and its own TYPES block: array
     sizes and all other constants are literals.
   - Types: int8_t, uint8_t, int16_t, uint16_t, int32_t, uint32_t, int64_t,
     uint64_t (on x86-64 these are signed/unsigned char, short, int and
     long: the index types asked of the corpus); arrays of them with one,
     two or three constant dimensions (4 to 40 cells in total, 256 for the
     programs indexed by an 8-bit counter; a single dimension may be as
     small as 2, and so may an array member of a union); structs and unions of the
     TYPES block, arrays of them; pointers to an integer type or to a
     struct. No floating point, no bitfield, no VLA.
   - Declarations come first in the body, one variable per declaration.
     Every scalar and every pointer has an initializer. An array, a struct
     or a union either has no initializer (its cells are then written by the
     body before they are read) or, for arrays of integers only, the
     all-zero initializer written {0}, {{0}} or {{{0}}} according to the
     number of dimensions.
   - Statements: expression statements that are an assignment "lv = e"
     (also between two structs of the same type), a compound assignment
     "lv op= e" or "lv++" / "lv--"; if / else (also "else if"); while;
     do-while; for (init and step are each one such statement, the condition
     one expression); break; continue; SNAP lines. Every branch and loop
     body is a braced block. Loops are nested up to depth 3. No function
     call, no switch, no goto, no return, no comma operator, no conditional
     operator, no sizeof.
   - Expressions (no side effect inside an expression): integer constants in
     decimal with the suffixes U, LL, ULL; variables; + - * / %; unary -;
     & | ^ << >>; < <= > >= == !=; && || (short circuit); casts between the
     integer types above; a[e], m[e][e], t[e][e][e]; s.f, p->f and any
     nesting of these with indexing (s[i].f, t.a[i], s[i].a[j], s[i].p.x,
     t.m[i][j]); *p, p[e] (e may be negative), *(p + e), *(p - e); &x,
     &a[e], &s[e].f, &m[e][0]; an array name (or array member) used as a
     pointer to its first element; pointer + integer and pointer - integer;
     p++ / p-- / p += e as statements; < > between pointers into the same
     array; the cast (uint8_t *) of the address of an integer object or of
     an array, used to read its bytes.

   Behaviour the results depend on
   -------------------------------
   No program has undefined or unspecified behaviour on any input of its
   declared ranges: no signed overflow, no division or modulo by zero, no
   shift out of range, no out-of-bounds access (every index, also those
   computed with unsigned wraparound, lands inside its dimension), no read
   of an uninitialized object (a cell, field or byte is read only after it
   has been written on that very run; where an aggregate is only partly
   written, the reads are guarded by the same bounds or by a tag field),
   no pointer formed outside [array, array + length], no dereference of a
   one-past-the-end pointer, no overlapping struct assignment other than
   between distinct elements or an element and itself (both defined), no
   assignment between two members of the same union (the value goes through
   a scalar local). Every loop terminates on every input. The results do
   depend on these implementation properties, common to gcc and clang on
   x86_64:
   - two's complement; int is 32 bits, long long is 64 bits; conversion of
     an out-of-range value to a signed integer type is modular;
   - unsigned arithmetic wraps (fully defined by the standard; a test
     target: several index computations wrap on purpose, for instance
     a[(uint32_t)(i + 4294967295U)], a[i - 1U] and 8-bit counters going
     from 255 to 0 as indices of 256-cell arrays);
   - little-endian byte order and the usual x86-64 layout, for the family
     pun and for ptr_byte_view: reading a union member other than the one
     last written reinterprets the bytes (C99 6.5.2.3 with TC3, supported
     by both compilers); the members involved have the same size and no
     padding, and every byte read was written; reading the bytes of an
     object through a pointer to uint8_t (unsigned char) is always defined.
     Struct padding bytes are never read.

   Output format
   -------------
   One line per execution of a snapshot point:
     S <id> <point> <in0> ... <ink> | <name>=<hex>
   and one line per concrete run:
     R <id> <in0> ... <ink> | <name0>=<hex0> ... <namem>=<hexm>
   - <ini>: the value passed for the i-th parameter, in decimal.
   - <hex>: exactly 16 lowercase hexadecimal digits. Kinds int, long: the
     value sign-extended to 64 bits (two's complement pattern). Kinds uint,
     ulong: the value zero-extended to 64 bits.
   - The S lines of a run are printed in execution order, immediately before
     the R line of that run: the S lines found between two R lines of a
     program all belong to the run of the second one (they repeat its
     inputs). A run that reaches no snapshot point prints only its R line.
   The last line is "TOTAL <records>", the number of S and R lines.

   Differences from the gauges oracle
   ----------------------------------
   1. Observed locals are filled from memory reads (arrays, struct fields,
      union members, pointer dereferences) before they are snapshotted.
   2. Extension: the TYPES-BEGIN / TYPES-END block described above, outside
      the PROG-BEGIN / PROG-END markers. A probe that rebuilds a harness
      from the program text must copy the TYPES block of a program in front
      of its function.
   3. Aggregates may be declared without initializer (the gauges oracle
      initializes every array with {0}); bodies use structs, unions, the
      operators . and ->, and multi-dimensional arrays.
   4. The kind "ofs" and the OBSERVE_BASE line are not used (the macro and
      the K_OFS driver code are kept only so that the driver text is the
      same as in the gauges oracle).

   Input enumeration (deterministic: no time, no addresses, no rand())
   -------------------------------------------------------------------
   When every parameter range has at most 256 values and the product of the
   range sizes is at most TUPLE_CAP, the program is run on every input tuple
   of its declared ranges (this is the case of nearly all programs).
   Otherwise each parameter gets a candidate list: the whole range when it
   is small (at most 256 values for a single parameter, 12 with two
   parameters, 6 with more), otherwise lo, lo+1, hi-1, hi, and -1, 0, 1
   when in range, plus samples drawn from a fixed-seed 64-bit LCG. The runs
   are the full cartesian product of the candidate lists when it has at
   most TUPLE_CAP tuples, otherwise the tuples made of lo/hi corners
   followed by RANDOM_TUPLES tuples drawn from the candidate lists.

   Self-checks (any violation is reported on stderr and makes the exit
   status 2): every program stores exactly its declared observation slots;
   every recorded value fits its declared kind; every SNAP names an observed
   local of the running program; the snapshot buffer never overflows (no
   record is ever dropped). */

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
   Family seg: segmented one-dimensional array loops (ids 1 to 45)
   ======================================================================== */

/* Forward fill of the whole array, then reads at k and at the mirrored index. */
/* PROG-BEGIN id=1 name=seg_fwd_fill */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_1(int32_t k)
{
    int32_t a[10];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 10; i++) {
        a[i] = i * 3 + 1;
    }
    x = a[k];
    SNAP(1, x);
    x = a[9 - k];
    SNAP(2, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=1 */
static void call_1(const arg_t *v) { prog_1((int32_t)v[0].i); }
static const prog_desc_t desc_1 = {
    1, "seg_fwd_fill", call_1,
    1, {PS("k", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Forward fill; inside the loop reads the cell just written and the one before it. */
/* PROG-BEGIN id=2 name=seg_fwd_read_behind */
/* IN c -3 3 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_2(int32_t c)
{
    int32_t a[12];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 12; i++) {
        a[i] = c + i;
        if (i > 0) {
            x = a[i - 1];
            SNAP(1, x);
        }
        y = a[i];
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=2 */
static void call_2(const arg_t *v) { prog_2((int32_t)v[0].i); }
static const prog_desc_t desc_2 = {
    2, "seg_fwd_read_behind", call_2,
    1, {PS("c", -3LL, 3LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Backward fill (i--), reading the cell above the cursor inside the loop. */
/* PROG-BEGIN id=3 name=seg_bwd_fill */
/* IN k 0 11 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_3(int32_t k)
{
    int32_t a[12];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 11; i >= 0; i--) {
        a[i] = 100 - i;
        if (i < 11) {
            y = a[i + 1];
            SNAP(1, y);
        }
    }
    x = a[k];
    SNAP(2, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=3 */
static void call_3(const arg_t *v) { prog_3((int32_t)v[0].i); }
static const prog_desc_t desc_3 = {
    3, "seg_bwd_fill", call_3,
    1, {PS("k", 0LL, 11LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Stride 2 over a zero-initialized array: even cells 7, odd cells 0. */
/* PROG-BEGIN id=4 name=seg_stride2 */
/* IN k 0 15 */
/* OBS i int */
/* OBS x int */
static void prog_4(int32_t k)
{
    int32_t a[16] = {0};
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 16; i += 2) {
        a[i] = 7;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=4 */
static void call_4(const arg_t *v) { prog_4((int32_t)v[0].i); }
static const prog_desc_t desc_4 = {
    4, "seg_stride2", call_4,
    1, {PS("k", 0LL, 15LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Even cells in a first pass, odd cells in a second one; the array has no initializer. */
/* PROG-BEGIN id=5 name=seg_stride2_two_pass */
/* IN k 0 13 */
/* IN c 1 4 */
/* OBS x int */
/* OBS i int */
static void prog_5(int32_t k, int32_t c)
{
    int32_t a[14];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 14; i += 2) {
        a[i] = c;
    }
    for (i = 1; i < 14; i += 2) {
        a[i] = -c;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, i);
}
/* PROG-END id=5 */
static void call_5(const arg_t *v) { prog_5((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_5 = {
    5, "seg_stride2_two_pass", call_5,
    2, {PS("k", 0LL, 13LL), PS("c", 1LL, 4LL)},
    2, {{"x", K_INT, 0}, {"i", K_INT, 0}}
};

/* Two interleaved stride-3 passes over a zero-initialized array, then a full read loop. */
/* PROG-BEGIN id=6 name=seg_stride3 */
/* IN c 0 2 */
/* OBS i int */
/* OBS x int */
static void prog_6(int32_t c)
{
    int32_t a[15] = {0};
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 15; i += 3) {
        a[i] = i + c;
    }
    for (i = 1; i < 15; i += 3) {
        a[i] = -i;
    }
    for (i = 0; i < 15; i++) {
        x = a[i];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=6 */
static void call_6(const arg_t *v) { prog_6((int32_t)v[0].i); }
static const prog_desc_t desc_6 = {
    6, "seg_stride3", call_6,
    1, {PS("c", 0LL, 2LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Two cursors moving towards each other over an odd-sized array; the middle cell is written last. */
/* PROG-BEGIN id=7 name=seg_two_cursors */
/* IN k 0 10 */
/* OBS lo int */
/* OBS hi int */
/* OBS x int */
static void prog_7(int32_t k)
{
    int32_t a[11];
    int32_t lo = 0;
    int32_t hi = 10;
    int32_t x = 0;
    while (lo < hi) {
        a[lo] = 1;
        a[hi] = 2;
        lo++;
        hi--;
    }
    if (lo == hi) {
        a[lo] = 3;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, lo);
    OBSERVE(1, hi);
    OBSERVE(2, x);
}
/* PROG-END id=7 */
static void call_7(const arg_t *v) { prog_7((int32_t)v[0].i); }
static const prog_desc_t desc_7 = {
    7, "seg_two_cursors", call_7,
    1, {PS("k", 0LL, 10LL)},
    3, {{"lo", K_INT, 0}, {"hi", K_INT, 0}, {"x", K_INT, 0}}
};

/* Two cursors over the prefix of length n of a zero-initialized array. */
/* PROG-BEGIN id=8 name=seg_two_cursors_param */
/* IN n 0 16 */
/* IN k 0 15 */
/* OBS lo int */
/* OBS hi int */
/* OBS x int */
static void prog_8(int32_t n, int32_t k)
{
    int32_t a[16] = {0};
    int32_t lo = 0;
    int32_t hi = n - 1;
    int32_t x = 0;
    while (lo <= hi) {
        a[lo] = lo + 1;
        lo++;
        if (lo <= hi) {
            a[hi] = -hi;
            hi--;
        }
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, lo);
    OBSERVE(1, hi);
    OBSERVE(2, x);
}
/* PROG-END id=8 */
static void call_8(const arg_t *v) { prog_8((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_8 = {
    8, "seg_two_cursors_param", call_8,
    2, {PS("n", 0LL, 16LL), PS("k", 0LL, 15LL)},
    3, {{"lo", K_INT, 0}, {"hi", K_INT, 0}, {"x", K_INT, 0}}
};

/* Initializes a[0..n-1] only; reads a[k] only when k < n. */
/* PROG-BEGIN id=9 name=seg_partial_init_below */
/* IN n 0 12 */
/* IN k 0 11 */
/* OBS i int */
/* OBS x int */
static void prog_9(int32_t n, int32_t k)
{
    int32_t a[12];
    int32_t i = 0;
    int32_t x = -1;
    for (i = 0; i < n; i++) {
        a[i] = i + 10;
    }
    if (k < n) {
        x = a[k];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=9 */
static void call_9(const arg_t *v) { prog_9((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_9 = {
    9, "seg_partial_init_below", call_9,
    2, {PS("n", 0LL, 12LL), PS("k", 0LL, 11LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Full fill with 5, prefix of length n refilled with 9; reads below, at and above n. */
/* PROG-BEGIN id=10 name=seg_partial_init_at */
/* IN n 0 12 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_10(int32_t n)
{
    int32_t a[12];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t z = 0;
    for (i = 0; i < 12; i++) {
        a[i] = 5;
    }
    for (i = 0; i < n; i++) {
        a[i] = 9;
    }
    if (n > 0) {
        x = a[n - 1];
        SNAP(1, x);
    }
    if (n < 12) {
        y = a[n];
        SNAP(2, y);
    }
    if (n < 11) {
        z = a[n + 1];
        SNAP(3, z);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, z);
}
/* PROG-END id=10 */
static void call_10(const arg_t *v) { prog_10((int32_t)v[0].i); }
static const prog_desc_t desc_10 = {
    10, "seg_partial_init_at", call_10,
    1, {PS("n", 0LL, 12LL)},
    4, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"z", K_INT, 0}}
};

/* One loop fills [0, n), a second one continues from the same counter up to the end. */
/* PROG-BEGIN id=11 name=seg_partial_then_rest */
/* IN n 0 10 */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_11(int32_t n, int32_t k)
{
    int32_t a[10];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        a[i] = 1;
    }
    SNAP(1, i);
    while (i < 10) {
        a[i] = 2;
        i++;
    }
    x = a[k];
    SNAP(2, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=11 */
static void call_11(const arg_t *v) { prog_11((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_11 = {
    11, "seg_partial_then_rest", call_11,
    2, {PS("n", 0LL, 10LL), PS("k", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Fill loop left by break when the counter reaches n. */
/* PROG-BEGIN id=12 name=seg_break_early */
/* IN n 0 12 */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_12(int32_t n, int32_t k)
{
    int32_t a[10] = {0};
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 10; i++) {
        if (i == n) {
            break;
        }
        a[i] = i + 1;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=12 */
static void call_12(const arg_t *v) { prog_12((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_12 = {
    12, "seg_break_early", call_12,
    2, {PS("n", 0LL, 12LL), PS("k", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Linear search with break on the value read from the array. */
/* PROG-BEGIN id=13 name=seg_break_on_value */
/* IN t 0 7 */
/* OBS i int */
/* OBS x int */
static void prog_13(int32_t t)
{
    int32_t a[12];
    int32_t i = 0;
    int32_t x = -1;
    for (i = 0; i < 12; i++) {
        a[i] = (i * 5) % 7;
    }
    i = 0;
    while (i < 12) {
        x = a[i];
        SNAP(1, x);
        if (x == t) {
            break;
        }
        i++;
    }
    SNAP(2, i);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=13 */
static void call_13(const arg_t *v) { prog_13((int32_t)v[0].i); }
static const prog_desc_t desc_13 = {
    13, "seg_break_on_value", call_13,
    1, {PS("t", 0LL, 7LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Loop bound is a parameter; a second loop sums the initialized prefix. */
/* PROG-BEGIN id=14 name=seg_bound_param */
/* IN n 0 20 */
/* OBS i int */
/* OBS s int */
/* OBS x int */
static void prog_14(int32_t n)
{
    int32_t a[20];
    int32_t i = 0;
    int32_t s = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        a[i] = n - i;
    }
    for (i = 0; i < n; i++) {
        x = a[i];
        s += x;
        SNAP(1, x);
    }
    SNAP(2, s);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
    OBSERVE(2, x);
}
/* PROG-END id=14 */
static void call_14(const arg_t *v) { prog_14((int32_t)v[0].i); }
static const prog_desc_t desc_14 = {
    14, "seg_bound_param", call_14,
    1, {PS("n", 0LL, 20LL)},
    3, {{"i", K_INT, 0}, {"s", K_INT, 0}, {"x", K_INT, 0}}
};

/* Whole array set to 4, then a prefix of length n set to 8; reads every cell. */
/* PROG-BEGIN id=15 name=seg_reinit_prefix */
/* IN n 0 10 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_15(int32_t n)
{
    int32_t a[10];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < 10; i++) {
        a[i] = 4;
    }
    for (i = 0; i < n; i++) {
        a[i] = 8;
    }
    for (j = 0; j < 10; j++) {
        x = a[j];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=15 */
static void call_15(const arg_t *v) { prog_15((int32_t)v[0].i); }
static const prog_desc_t desc_15 = {
    15, "seg_reinit_prefix", call_15,
    1, {PS("n", 0LL, 10LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Whole array set to 1, then the suffix starting at n set to -1. */
/* PROG-BEGIN id=16 name=seg_reinit_suffix */
/* IN n 0 10 */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_16(int32_t n, int32_t k)
{
    int32_t a[10];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 10; i++) {
        a[i] = 1;
    }
    for (i = n; i < 10; i++) {
        a[i] = -1;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=16 */
static void call_16(const arg_t *v) { prog_16((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_16 = {
    16, "seg_reinit_suffix", call_16,
    2, {PS("n", 0LL, 10LL), PS("k", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Identity fill, then a second pass overwrites the constant sub-range [3, 7). */
/* PROG-BEGIN id=17 name=seg_overwrite_subrange */
/* IN c -2 2 */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_17(int32_t c, int32_t k)
{
    int32_t a[10];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 10; i++) {
        a[i] = i;
    }
    for (i = 3; i < 7; i++) {
        a[i] = 50 + c;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=17 */
static void call_17(const arg_t *v) { prog_17((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_17 = {
    17, "seg_overwrite_subrange", call_17,
    2, {PS("c", -2LL, 2LL), PS("k", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* memset-like loop over a byte array with a byte value taken from the parameter. */
/* PROG-BEGIN id=18 name=seg_memset_like */
/* IN v 0 255 */
/* OBS i int */
/* OBS x uint */
static void prog_18(uint8_t v)
{
    uint8_t b[24];
    int32_t i = 0;
    uint32_t x = 0U;
    for (i = 0; i < 24; i++) {
        b[i] = v;
    }
    x = b[v % 24];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=18 */
static void call_18(const arg_t *v) { prog_18((uint8_t)v[0].u); }
static const prog_desc_t desc_18 = {
    18, "seg_memset_like", call_18,
    1, {PU("v", 0ULL, 255ULL)},
    2, {{"i", K_INT, 0}, {"x", K_UINT, 0}}
};

/* Copy loop between two arrays. */
/* PROG-BEGIN id=19 name=seg_copy_fwd */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
static void prog_19(int32_t k)
{
    int32_t a[8];
    int32_t b[8];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 8; i++) {
        a[i] = i * i;
    }
    for (i = 0; i < 8; i++) {
        b[i] = a[i];
    }
    x = b[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=19 */
static void call_19(const arg_t *v) { prog_19((int32_t)v[0].i); }
static const prog_desc_t desc_19 = {
    19, "seg_copy_fwd", call_19,
    1, {PS("k", 0LL, 7LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Copy loop writing the destination in reverse order. */
/* PROG-BEGIN id=20 name=seg_copy_reverse */
/* IN k 0 8 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_20(int32_t k)
{
    int16_t a[9];
    int16_t b[9];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 9; i++) {
        a[i] = (int16_t)(i * 11 - 40);
    }
    for (i = 0; i < 9; i++) {
        b[8 - i] = a[i];
    }
    x = b[k];
    SNAP(1, x);
    y = a[k];
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=20 */
static void call_20(const arg_t *v) { prog_20((int32_t)v[0].i); }
static const prog_desc_t desc_20 = {
    20, "seg_copy_reverse", call_20,
    1, {PS("k", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Copies a prefix of length n into a zero-initialized array, adding one. */
/* PROG-BEGIN id=21 name=seg_copy_partial */
/* IN n 0 8 */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
static void prog_21(int32_t n, int32_t k)
{
    int32_t a[8];
    int32_t b[8] = {0};
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 8; i++) {
        a[i] = 20 + i;
    }
    for (i = 0; i < n; i++) {
        b[i] = a[i] + 1;
    }
    x = b[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=21 */
static void call_21(const arg_t *v) { prog_21((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_21 = {
    21, "seg_copy_partial", call_21,
    2, {PS("n", 0LL, 8LL), PS("k", 0LL, 7LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Shifts the array left by one cell (a[i] = a[i + 1]); the last cell keeps its value. */
/* PROG-BEGIN id=22 name=seg_shift_left */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_22(int32_t k)
{
    int32_t a[10];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 10; i++) {
        a[i] = i * 2;
    }
    for (i = 0; i < 9; i++) {
        a[i] = a[i + 1];
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=22 */
static void call_22(const arg_t *v) { prog_22((int32_t)v[0].i); }
static const prog_desc_t desc_22 = {
    22, "seg_shift_left", call_22,
    1, {PS("k", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Ascending a[i + 1] = a[i]: the overlap propagates the first cell everywhere. */
/* PROG-BEGIN id=23 name=seg_shift_right_overlap */
/* IN c -4 4 */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
static void prog_23(int32_t c, int32_t k)
{
    int32_t a[8];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 8; i++) {
        a[i] = c + i * 3;
    }
    for (i = 0; i < 7; i++) {
        a[i + 1] = a[i];
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=23 */
static void call_23(const arg_t *v) { prog_23((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_23 = {
    23, "seg_shift_right_overlap", call_23,
    2, {PS("c", -4LL, 4LL), PS("k", 0LL, 7LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Descending a[i + 1] = a[i]: a real shift right, then the first cell is replaced. */
/* PROG-BEGIN id=24 name=seg_shift_right_down */
/* IN c -4 4 */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
static void prog_24(int32_t c, int32_t k)
{
    int32_t a[8];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 8; i++) {
        a[i] = 10 * i;
    }
    for (i = 6; i >= 0; i--) {
        a[i + 1] = a[i];
    }
    a[0] = c;
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=24 */
static void call_24(const arg_t *v) { prog_24((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_24 = {
    24, "seg_shift_right_down", call_24,
    2, {PS("c", -4LL, 4LL), PS("k", 0LL, 7LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Removes the cell at index n by shifting the cells above it to the left. */
/* PROG-BEGIN id=25 name=seg_shift_from_param */
/* IN n 0 9 */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_25(int32_t n, int32_t k)
{
    int32_t a[10];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 10; i++) {
        a[i] = i + 100;
    }
    for (i = n; i < 9; i++) {
        a[i] = a[i + 1];
    }
    a[9] = 0;
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=25 */
static void call_25(const arg_t *v) { prog_25((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_25 = {
    25, "seg_shift_from_param", call_25,
    2, {PS("n", 0LL, 9LL), PS("k", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Unsigned index; ascending fill, then a descending pass writing a[i - 1u]. */
/* PROG-BEGIN id=26 name=seg_idx_unsigned */
/* IN k 0 11 */
/* OBS i uint */
/* OBS x int */
static void prog_26(uint32_t k)
{
    int32_t a[12];
    uint32_t i = 0U;
    int32_t x = 0;
    for (i = 0U; i < 12U; i++) {
        a[i] = (int32_t)i;
    }
    for (i = 12U; i > 6U; i--) {
        a[i - 1U] = a[i - 1U] * 2 + 1;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=26 */
static void call_26(const arg_t *v) { prog_26((uint32_t)v[0].u); }
static const prog_desc_t desc_26 = {
    26, "seg_idx_unsigned", call_26,
    1, {PU("k", 0ULL, 11ULL)},
    2, {{"i", K_UINT, 0}, {"x", K_INT, 0}}
};

/* Index computed with an unsigned wraparound: (uint32_t)(i + 4294967295u) is i - 1. */
/* PROG-BEGIN id=27 name=seg_idx_unsigned_wrap */
/* IN k 0 9 */
/* OBS i uint */
/* OBS x int */
static void prog_27(uint32_t k)
{
    int32_t a[10];
    uint32_t i = 1U;
    int32_t x = 0;
    for (i = 1U; i <= 10U; i++) {
        a[(uint32_t)(i + 4294967295U)] = (int32_t)i * 2;
    }
    x = a[k];
    SNAP(1, x);
    x = a[(uint32_t)(k + 4294967287U + 9U)];
    SNAP(2, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=27 */
static void call_27(const arg_t *v) { prog_27((uint32_t)v[0].u); }
static const prog_desc_t desc_27 = {
    27, "seg_idx_unsigned_wrap", call_27,
    1, {PU("k", 0ULL, 9ULL)},
    2, {{"i", K_UINT, 0}, {"x", K_INT, 0}}
};

/* Descending unsigned counter that leaves the loop by wrapping below zero. */
/* PROG-BEGIN id=28 name=seg_idx_unsigned_down_wrap */
/* IN c 0 3 */
/* IN k 0 9 */
/* OBS i uint */
/* OBS x int */
static void prog_28(int32_t c, uint32_t k)
{
    int32_t a[10];
    uint32_t i = 9U;
    int32_t x = 0;
    for (i = 9U; i < 10U; i--) {
        a[i] = (int32_t)(i * 3U) - c;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=28 */
static void call_28(const arg_t *v) { prog_28((int32_t)v[0].i, (uint32_t)v[1].u); }
static const prog_desc_t desc_28 = {
    28, "seg_idx_unsigned_down_wrap", call_28,
    2, {PS("c", 0LL, 3LL), PU("k", 0ULL, 9ULL)},
    2, {{"i", K_UINT, 0}, {"x", K_INT, 0}}
};

/* 64-bit signed index and parameter. */
/* PROG-BEGIN id=29 name=seg_idx_long */
/* IN k 0 13 */
/* OBS i long */
/* OBS x int */
static void prog_29(int64_t k)
{
    int32_t a[14];
    int64_t i = 0LL;
    int32_t x = 0;
    for (i = 0LL; i < 14LL; i++) {
        a[i] = (int32_t)(i * i) - 7;
    }
    x = a[k];
    SNAP(1, x);
    x = a[13LL - k];
    SNAP(2, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=29 */
static void call_29(const arg_t *v) { prog_29((int64_t)v[0].i); }
static const prog_desc_t desc_29 = {
    29, "seg_idx_long", call_29,
    1, {PS("k", 0LL, 13LL)},
    2, {{"i", K_LONG, 0}, {"x", K_INT, 0}}
};

/* 8-bit unsigned index wrapping from 255 to 0 over a 256-cell array. */
/* PROG-BEGIN id=30 name=seg_idx_uchar */
/* IN k 0 255 */
/* OBS j uint */
/* OBS x int */
static void prog_30(uint8_t k)
{
    int32_t a[256];
    uint8_t j = 0;
    int32_t x = 0;
    do {
        a[j] = (int32_t)j * 2 - 255;
        j++;
    } while (j != 0);
    x = a[k];
    SNAP(1, x);
    j = (uint8_t)(k + 200);
    x = a[j];
    SNAP(2, x);
    /* EPILOGUE */
    OBSERVE(0, j);
    OBSERVE(1, x);
}
/* PROG-END id=30 */
static void call_30(const arg_t *v) { prog_30((uint8_t)v[0].u); }
static const prog_desc_t desc_30 = {
    30, "seg_idx_uchar", call_30,
    1, {PU("k", 0ULL, 255ULL)},
    2, {{"j", K_UINT, 0}, {"x", K_INT, 0}}
};

/* 256 writes through an 8-bit index that starts at s and wraps once. */
/* PROG-BEGIN id=31 name=seg_idx_uchar_offset */
/* IN s 224 255 */
/* OBS j uint */
/* OBS n int */
/* OBS x int */
static void prog_31(uint8_t s)
{
    int16_t a[256];
    uint8_t j = s;
    int32_t n = 0;
    int32_t x = 0;
    for (n = 0; n < 256; n++) {
        a[j] = (int16_t)n;
        j++;
    }
    x = a[0];
    SNAP(1, x);
    x = a[255];
    SNAP(2, x);
    x = a[s];
    SNAP(3, x);
    /* EPILOGUE */
    OBSERVE(0, j);
    OBSERVE(1, n);
    OBSERVE(2, x);
}
/* PROG-END id=31 */
static void call_31(const arg_t *v) { prog_31((uint8_t)v[0].u); }
static const prog_desc_t desc_31 = {
    31, "seg_idx_uchar_offset", call_31,
    1, {PU("s", 224ULL, 255ULL)},
    3, {{"j", K_UINT, 0}, {"n", K_INT, 0}, {"x", K_INT, 0}}
};

/* 16-bit signed index, descending. */
/* PROG-BEGIN id=32 name=seg_idx_short */
/* IN k 0 29 */
/* OBS i int */
/* OBS x int */
static void prog_32(int16_t k)
{
    int32_t a[30];
    int16_t i = 29;
    int32_t x = 0;
    for (i = 29; i >= 0; i--) {
        a[i] = i * 100 - 1000;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=32 */
static void call_32(const arg_t *v) { prog_32((int16_t)v[0].i); }
static const prog_desc_t desc_32 = {
    32, "seg_idx_short", call_32,
    1, {PS("k", 0LL, 29LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* 8-bit signed index and parameter over a 16-bit array. */
/* PROG-BEGIN id=33 name=seg_idx_int8 */
/* IN k 0 19 */
/* OBS i int */
/* OBS x int */
static void prog_33(int8_t k)
{
    int16_t a[20];
    int8_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 20; i++) {
        a[i] = (int16_t)(i * i - 50);
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=33 */
static void call_33(const arg_t *v) { prog_33((int8_t)v[0].i); }
static const prog_desc_t desc_33 = {
    33, "seg_idx_int8", call_33,
    1, {PS("k", 0LL, 19LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Unsigned index, a[i - 1u] = a[i] + 1: a shift left with an update. */
/* PROG-BEGIN id=34 name=seg_idx_minus_1u */
/* IN k 0 7 */
/* OBS i uint */
/* OBS x int */
static void prog_34(uint32_t k)
{
    int32_t a[8];
    uint32_t i = 0U;
    int32_t x = 0;
    for (i = 0U; i < 8U; i++) {
        a[i] = (int32_t)i * 4;
    }
    for (i = 1U; i < 8U; i++) {
        a[i - 1U] = a[i] + 1;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=34 */
static void call_34(const arg_t *v) { prog_34((uint32_t)v[0].u); }
static const prog_desc_t desc_34 = {
    34, "seg_idx_minus_1u", call_34,
    1, {PU("k", 0ULL, 7ULL)},
    2, {{"i", K_UINT, 0}, {"x", K_INT, 0}}
};

/* Signed counter converted to unsigned before the subtraction used as index. */
/* PROG-BEGIN id=35 name=seg_idx_mixed_sub */
/* IN n 0 9 */
/* IN k 0 8 */
/* OBS i int */
/* OBS x int */
static void prog_35(int32_t n, int32_t k)
{
    int32_t a[9] = {0};
    int32_t i = 0;
    int32_t x = 0;
    for (i = n; i >= 1; i--) {
        a[(uint32_t)i - 1U] = i;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=35 */
static void call_35(const arg_t *v) { prog_35((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_35 = {
    35, "seg_idx_mixed_sub", call_35,
    2, {PS("n", 0LL, 9LL), PS("k", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Single loop writing 1 below n and 2 from n on. */
/* PROG-BEGIN id=36 name=seg_fill_cond_value */
/* IN n 0 12 */
/* IN k 0 11 */
/* OBS i int */
/* OBS x int */
static void prog_36(int32_t n, int32_t k)
{
    int32_t a[12];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 12; i++) {
        if (i < n) {
            a[i] = 1;
        } else {
            a[i] = 2;
        }
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=36 */
static void call_36(const arg_t *v) { prog_36((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_36 = {
    36, "seg_fill_cond_value", call_36,
    2, {PS("n", 0LL, 12LL), PS("k", 0LL, 11LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Two while loops sharing the counter, then a read loop over the whole array. */
/* PROG-BEGIN id=37 name=seg_while_fill */
/* IN n 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_37(int32_t n)
{
    int32_t a[9];
    int32_t i = 0;
    int32_t x = 0;
    while (i < n) {
        a[i] = i;
        i++;
    }
    while (i < 9) {
        a[i] = -1;
        i++;
    }
    for (i = 0; i < 9; i++) {
        x = a[i];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=37 */
static void call_37(const arg_t *v) { prog_37((int32_t)v[0].i); }
static const prog_desc_t desc_37 = {
    37, "seg_while_fill", call_37,
    1, {PS("n", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* do-while fill of at least one cell of a zero-initialized array. */
/* PROG-BEGIN id=38 name=seg_do_while_fill */
/* IN n 1 10 */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_38(int32_t n, int32_t k)
{
    int32_t a[10] = {0};
    int32_t i = 0;
    int32_t x = 0;
    do {
        a[i] = 30 - i;
        i++;
    } while (i < n);
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=38 */
static void call_38(const arg_t *v) { prog_38((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_38 = {
    38, "seg_do_while_fill", call_38,
    2, {PS("n", 1LL, 10LL), PS("k", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Fill with a parameter-dependent value, then a running sum snapshotted in the loop. */
/* PROG-BEGIN id=39 name=seg_fill_then_sum */
/* IN c -5 5 */
/* OBS i int */
/* OBS s int */
static void prog_39(int32_t c)
{
    int32_t a[13];
    int32_t i = 0;
    int32_t s = 0;
    for (i = 0; i < 13; i++) {
        a[i] = c * i + 1;
    }
    for (i = 0; i < 13; i++) {
        s += a[i];
        SNAP(1, s);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
}
/* PROG-END id=39 */
static void call_39(const arg_t *v) { prog_39((int32_t)v[0].i); }
static const prog_desc_t desc_39 = {
    39, "seg_fill_then_sum", call_39,
    1, {PS("c", -5LL, 5LL)},
    2, {{"i", K_INT, 0}, {"s", K_INT, 0}}
};

/* Outer loop r refills the suffix starting at r with r (nested loops). */
/* PROG-BEGIN id=40 name=seg_nested_refill */
/* IN n 0 8 */
/* IN k 0 7 */
/* OBS r int */
/* OBS i int */
/* OBS x int */
static void prog_40(int32_t n, int32_t k)
{
    int32_t a[8] = {0};
    int32_t r = 0;
    int32_t i = 0;
    int32_t x = 0;
    for (r = 0; r < n; r++) {
        for (i = r; i < 8; i++) {
            a[i] = r + 1;
        }
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, i);
    OBSERVE(2, x);
}
/* PROG-END id=40 */
static void call_40(const arg_t *v) { prog_40((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_40 = {
    40, "seg_nested_refill", call_40,
    2, {PS("n", 0LL, 8LL), PS("k", 0LL, 7LL)},
    3, {{"r", K_INT, 0}, {"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Reverses the prefix of length n in place with two cursors. */
/* PROG-BEGIN id=41 name=seg_swap_reverse */
/* IN n 0 9 */
/* IN k 0 8 */
/* OBS lo int */
/* OBS hi int */
/* OBS x int */
static void prog_41(int32_t n, int32_t k)
{
    int32_t a[9];
    int32_t lo = 0;
    int32_t hi = n - 1;
    int32_t t = 0;
    int32_t x = 0;
    for (lo = 0; lo < 9; lo++) {
        a[lo] = lo * lo;
    }
    lo = 0;
    while (lo < hi) {
        t = a[lo];
        a[lo] = a[hi];
        a[hi] = t;
        lo++;
        hi--;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, lo);
    OBSERVE(1, hi);
    OBSERVE(2, x);
}
/* PROG-END id=41 */
static void call_41(const arg_t *v) { prog_41((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_41 = {
    41, "seg_swap_reverse", call_41,
    2, {PS("n", 0LL, 9LL), PS("k", 0LL, 8LL)},
    3, {{"lo", K_INT, 0}, {"hi", K_INT, 0}, {"x", K_INT, 0}}
};

/* In-place prefix sums: a[i] = a[i - 1] + a[i]. */
/* PROG-BEGIN id=42 name=seg_prefix_sum */
/* IN c 0 3 */
/* OBS i int */
/* OBS x int */
static void prog_42(int32_t c)
{
    int32_t a[10];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 10; i++) {
        a[i] = i + c;
    }
    for (i = 1; i < 10; i++) {
        a[i] = a[i - 1] + a[i];
        x = a[i];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=42 */
static void call_42(const arg_t *v) { prog_42((int32_t)v[0].i); }
static const prog_desc_t desc_42 = {
    42, "seg_prefix_sum", call_42,
    1, {PS("c", 0LL, 3LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Reads the last cell written by a loop with a parameter bound, and the first one. */
/* PROG-BEGIN id=43 name=seg_last_written */
/* IN n 0 14 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_43(int32_t n)
{
    int32_t a[14];
    int32_t i = 0;
    int32_t x = -1;
    int32_t y = -1;
    for (i = 0; i < n; i++) {
        a[i] = 3 * i + 2;
    }
    if (n > 0) {
        x = a[n - 1];
        SNAP(1, x);
        y = a[0];
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=43 */
static void call_43(const arg_t *v) { prog_43((int32_t)v[0].i); }
static const prog_desc_t desc_43 = {
    43, "seg_last_written", call_43,
    1, {PS("n", 0LL, 14LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Fill loop skipping one residue class modulo 3 with continue. */
/* PROG-BEGIN id=44 name=seg_continue_skip */
/* IN m 0 2 */
/* IN k 0 11 */
/* OBS i int */
/* OBS x int */
static void prog_44(int32_t m, int32_t k)
{
    int32_t a[12] = {0};
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 12; i++) {
        if (i % 3 == m) {
            continue;
        }
        a[i] = i + 1;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=44 */
static void call_44(const arg_t *v) { prog_44((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_44 = {
    44, "seg_continue_skip", call_44,
    2, {PS("m", 0LL, 2LL), PS("k", 0LL, 11LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* 16-bit unsigned index with stride 5 over a 40-cell zero-initialized array. */
/* PROG-BEGIN id=45 name=seg_idx_u16_stride */
/* IN k 0 39 */
/* OBS i uint */
/* OBS x int */
static void prog_45(int32_t k)
{
    int32_t a[40] = {0};
    uint16_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 40; i += 5) {
        a[i] = i + 1;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=45 */
static void call_45(const arg_t *v) { prog_45((int32_t)v[0].i); }
static const prog_desc_t desc_45 = {
    45, "seg_idx_u16_stride", call_45,
    1, {PS("k", 0LL, 39LL)},
    2, {{"i", K_UINT, 0}, {"x", K_INT, 0}}
};

/* ========================================================================
   Family md: two- and three-dimensional arrays (ids 46 to 62)
   ======================================================================== */

/* Row-major fill of a 4x5 matrix, read at a parameter cell. */
/* PROG-BEGIN id=46 name=md_row_fill */
/* IN r 0 3 */
/* IN c 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_46(int32_t r, int32_t c)
{
    int32_t m[4][5];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < 4; i++) {
        for (j = 0; j < 5; j++) {
            m[i][j] = i * 10 + j;
        }
    }
    x = m[r][c];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=46 */
static void call_46(const arg_t *v) { prog_46((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_46 = {
    46, "md_row_fill", call_46,
    2, {PS("r", 0LL, 3LL), PS("c", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Column-major fill (outer loop on the second index), descending rows. */
/* PROG-BEGIN id=47 name=md_col_major */
/* IN r 0 4 */
/* IN c 0 5 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_47(int32_t r, int32_t c)
{
    int16_t m[5][6];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (j = 0; j < 6; j++) {
        for (i = 4; i >= 0; i--) {
            m[i][j] = (int16_t)(j * 7 - i);
        }
    }
    x = m[r][c];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=47 */
static void call_47(const arg_t *v) { prog_47((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_47 = {
    47, "md_col_major", call_47,
    2, {PS("r", 0LL, 4LL), PS("c", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Diagonal fill of a zero-initialized 6x6 matrix. */
/* PROG-BEGIN id=48 name=md_diag */
/* IN r 0 5 */
/* IN c 0 5 */
/* OBS i int */
/* OBS x int */
static void prog_48(int32_t r, int32_t c)
{
    int32_t m[6][6] = {{0}};
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 6; i++) {
        m[i][i] = i + 1;
    }
    x = m[r][c];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=48 */
static void call_48(const arg_t *v) { prog_48((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_48 = {
    48, "md_diag", call_48,
    2, {PS("r", 0LL, 5LL), PS("c", 0LL, 5LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Anti-diagonal fill m[i][4 - i] over a matrix first cleared by two nested loops. */
/* PROG-BEGIN id=49 name=md_antidiag */
/* IN r 0 4 */
/* IN c 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_49(int32_t r, int32_t c)
{
    int32_t m[5][5];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < 5; i++) {
        for (j = 0; j < 5; j++) {
            m[i][j] = -1;
        }
    }
    for (i = 0; i < 5; i++) {
        m[i][4 - i] = i * 2;
    }
    x = m[r][c];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=49 */
static void call_49(const arg_t *v) { prog_49((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_49 = {
    49, "md_antidiag", call_49,
    2, {PS("r", 0LL, 4LL), PS("c", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Lower-triangular fill of a matrix without initializer; only cells with c <= r are read. */
/* PROG-BEGIN id=50 name=md_lower_tri */
/* IN r 0 5 */
/* IN c 0 5 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_50(int32_t r, int32_t c)
{
    int32_t m[6][6];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = -1;
    for (i = 0; i < 6; i++) {
        for (j = 0; j <= i; j++) {
            m[i][j] = i - j;
        }
    }
    if (c <= r) {
        x = m[r][c];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=50 */
static void call_50(const arg_t *v) { prog_50((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_50 = {
    50, "md_lower_tri", call_50,
    2, {PS("r", 0LL, 5LL), PS("c", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Strict upper-triangular fill of a zero-initialized matrix; every cell is read. */
/* PROG-BEGIN id=51 name=md_upper_tri */
/* IN r 0 4 */
/* IN c 0 6 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_51(int32_t r, int32_t c)
{
    int32_t m[5][7] = {{0}};
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < 5; i++) {
        for (j = i + 1; j < 7; j++) {
            m[i][j] = i * 7 + j;
        }
    }
    x = m[r][c];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=51 */
static void call_51(const arg_t *v) { prog_51((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_51 = {
    51, "md_upper_tri", call_51,
    2, {PS("r", 0LL, 4LL), PS("c", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Clears the matrix, then fills the single row r; reads a cell of row q. */
/* PROG-BEGIN id=52 name=md_one_row */
/* IN r 0 3 */
/* IN q 0 3 */
/* IN c 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_52(int32_t r, int32_t q, int32_t c)
{
    int32_t m[4][5];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < 4; i++) {
        for (j = 0; j < 5; j++) {
            m[i][j] = 0;
        }
    }
    for (j = 0; j < 5; j++) {
        m[r][j] = 7 + j;
    }
    x = m[q][c];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=52 */
static void call_52(const arg_t *v) { prog_52((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_52 = {
    52, "md_one_row", call_52,
    3, {PS("r", 0LL, 3LL), PS("q", 0LL, 3LL), PS("c", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Fills the single column c of a zero-initialized matrix; reads a cell of column q. */
/* PROG-BEGIN id=53 name=md_one_col */
/* IN c 0 3 */
/* IN q 0 3 */
/* IN r 0 5 */
/* OBS i int */
/* OBS x int */
static void prog_53(int32_t c, int32_t q, int32_t r)
{
    int32_t m[6][4] = {{0}};
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 6; i++) {
        m[i][c] = 40 - i;
    }
    x = m[r][q];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=53 */
static void call_53(const arg_t *v) { prog_53((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_53 = {
    53, "md_one_col", call_53,
    3, {PS("c", 0LL, 3LL), PS("q", 0LL, 3LL), PS("r", 0LL, 5LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Full fill of a 2x4x5 array with three nested loops. */
/* PROG-BEGIN id=54 name=md_3d_fill */
/* IN p 0 1 */
/* IN q 0 3 */
/* IN r 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS k int */
/* OBS x int */
static void prog_54(int32_t p, int32_t q, int32_t r)
{
    int32_t t[2][4][5];
    int32_t i = 0;
    int32_t j = 0;
    int32_t k = 0;
    int32_t x = 0;
    for (i = 0; i < 2; i++) {
        for (j = 0; j < 4; j++) {
            for (k = 0; k < 5; k++) {
                t[i][j][k] = i * 100 + j * 10 + k;
            }
        }
    }
    x = t[p][q][r];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, k);
    OBSERVE(3, x);
}
/* PROG-END id=54 */
static void call_54(const arg_t *v) { prog_54((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_54 = {
    54, "md_3d_fill", call_54,
    3, {PS("p", 0LL, 1LL), PS("q", 0LL, 3LL), PS("r", 0LL, 4LL)},
    4, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"k", K_INT, 0}, {"x", K_INT, 0}}
};

/* Fills the plane with middle index p of a zero-initialized 3x3x4 array. */
/* PROG-BEGIN id=55 name=md_3d_plane */
/* IN p 0 2 */
/* IN q 0 2 */
/* IN r 0 3 */
/* OBS i int */
/* OBS k int */
/* OBS x int */
/* OBS y int */
static void prog_55(int32_t p, int32_t q, int32_t r)
{
    int32_t t[3][3][4] = {{{0}}};
    int32_t i = 0;
    int32_t k = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 3; i++) {
        for (k = 0; k < 4; k++) {
            t[i][p][k] = 1 + i + k;
        }
    }
    x = t[2][q][r];
    SNAP(1, x);
    y = t[q][p][r];
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, k);
    OBSERVE(2, x);
    OBSERVE(3, y);
}
/* PROG-END id=55 */
static void call_55(const arg_t *v) { prog_55((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_55 = {
    55, "md_3d_plane", call_55,
    3, {PS("p", 0LL, 2LL), PS("q", 0LL, 2LL), PS("r", 0LL, 3LL)},
    4, {{"i", K_INT, 0}, {"k", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Transposes a 3x4 matrix into a 4x3 one. */
/* PROG-BEGIN id=56 name=md_transpose */
/* IN r 0 3 */
/* IN c 0 2 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_56(int32_t r, int32_t c)
{
    int32_t a[3][4];
    int32_t b[4][3];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < 3; i++) {
        for (j = 0; j < 4; j++) {
            a[i][j] = i * 4 + j;
        }
    }
    for (i = 0; i < 3; i++) {
        for (j = 0; j < 4; j++) {
            b[j][i] = a[i][j];
        }
    }
    x = b[r][c];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=56 */
static void call_56(const arg_t *v) { prog_56((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_56 = {
    56, "md_transpose", call_56,
    2, {PS("r", 0LL, 3LL), PS("c", 0LL, 2LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Copies row s onto row d of the same matrix (s and d may be equal). */
/* PROG-BEGIN id=57 name=md_row_copy */
/* IN s 0 3 */
/* IN d 0 3 */
/* IN c 0 3 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
/* OBS y int */
static void prog_57(int32_t s, int32_t d, int32_t c)
{
    int32_t m[4][4];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 4; i++) {
        for (j = 0; j < 4; j++) {
            m[i][j] = (i + 1) * (j + 2);
        }
    }
    for (j = 0; j < 4; j++) {
        m[d][j] = m[s][j];
    }
    x = m[d][c];
    SNAP(1, x);
    y = m[3 - d][c];
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
    OBSERVE(3, y);
}
/* PROG-END id=57 */
static void call_57(const arg_t *v) { prog_57((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_57 = {
    57, "md_row_copy", call_57,
    3, {PS("s", 0LL, 3LL), PS("d", 0LL, 3LL), PS("c", 0LL, 3LL)},
    4, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* One nested loop writing 1 on the border and 0 inside a 5x6 matrix. */
/* PROG-BEGIN id=58 name=md_border */
/* IN r 0 4 */
/* IN c 0 5 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_58(int32_t r, int32_t c)
{
    int8_t m[5][6];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < 5; i++) {
        for (j = 0; j < 6; j++) {
            if (i == 0 || i == 4 || j == 0 || j == 5) {
                m[i][j] = 1;
            } else {
                m[i][j] = 0;
            }
        }
    }
    x = m[r][c];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=58 */
static void call_58(const arg_t *v) { prog_58((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_58 = {
    58, "md_border", call_58,
    2, {PS("r", 0LL, 4LL), PS("c", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Row sums of a matrix stored into a one-dimensional array. */
/* PROG-BEGIN id=59 name=md_row_sum */
/* IN r 0 3 */
/* IN w 1 3 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_59(int32_t r, int32_t w)
{
    int32_t m[4][6];
    int32_t rs[4];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < 4; i++) {
        rs[i] = 0;
        for (j = 0; j < 6; j++) {
            m[i][j] = w * i - j;
            rs[i] += m[i][j];
        }
    }
    x = rs[r];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=59 */
static void call_59(const arg_t *v) { prog_59((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_59 = {
    59, "md_row_sum", call_59,
    2, {PS("r", 0LL, 3LL), PS("w", 1LL, 3LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Fills only the first n rows; a cell is read only when its row is below n. */
/* PROG-BEGIN id=60 name=md_partial_rows */
/* IN n 0 5 */
/* IN r 0 4 */
/* IN c 0 3 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_60(int32_t n, int32_t r, int32_t c)
{
    int32_t m[5][4];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = -1;
    for (i = 0; i < n; i++) {
        for (j = 0; j < 4; j++) {
            m[i][j] = n * 10 + i + j;
        }
    }
    if (r < n) {
        x = m[r][c];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=60 */
static void call_60(const arg_t *v) { prog_60((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_60 = {
    60, "md_partial_rows", call_60,
    3, {PS("n", 0LL, 5LL), PS("r", 0LL, 4LL), PS("c", 0LL, 3LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Unsigned indices with a wrapping offset on both dimensions. */
/* PROG-BEGIN id=61 name=md_idx_unsigned */
/* IN r 0 3 */
/* IN c 0 4 */
/* OBS i uint */
/* OBS j uint */
/* OBS x int */
static void prog_61(uint32_t r, uint32_t c)
{
    int32_t m[4][5];
    uint32_t i = 1U;
    uint32_t j = 1U;
    int32_t x = 0;
    for (i = 1U; i <= 4U; i++) {
        for (j = 5U; j >= 1U; j--) {
            m[(uint32_t)(i + 4294967295U)][j - 1U] = (int32_t)(i * j);
        }
    }
    x = m[r][c];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=61 */
static void call_61(const arg_t *v) { prog_61((uint32_t)v[0].u, (uint32_t)v[1].u); }
static const prog_desc_t desc_61 = {
    61, "md_idx_unsigned", call_61,
    2, {PU("r", 0ULL, 3ULL), PU("c", 0ULL, 4ULL)},
    3, {{"i", K_UINT, 0}, {"j", K_UINT, 0}, {"x", K_INT, 0}}
};

/* Triangular fill in three dimensions (k <= j <= i); guarded read. */
/* PROG-BEGIN id=62 name=md_tri_3d */
/* IN p 0 2 */
/* IN q 0 2 */
/* IN r 0 2 */
/* OBS i int */
/* OBS j int */
/* OBS k int */
/* OBS x int */
static void prog_62(int32_t p, int32_t q, int32_t r)
{
    int32_t t[3][3][3];
    int32_t i = 0;
    int32_t j = 0;
    int32_t k = 0;
    int32_t x = -1;
    for (i = 0; i < 3; i++) {
        for (j = 0; j <= i; j++) {
            for (k = 0; k <= j; k++) {
                t[i][j][k] = i + j + k;
            }
        }
    }
    if (q <= p && r <= q) {
        x = t[p][q][r];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, k);
    OBSERVE(3, x);
}
/* PROG-END id=62 */
static void call_62(const arg_t *v) { prog_62((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_62 = {
    62, "md_tri_3d", call_62,
    3, {PS("p", 0LL, 2LL), PS("q", 0LL, 2LL), PS("r", 0LL, 2LL)},
    4, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"k", K_INT, 0}, {"x", K_INT, 0}}
};

/* ========================================================================
   Family aos: arrays of structs, structs holding arrays (ids 63 to 84)
   ======================================================================== */

/* Both fields of every element written in one loop. */
/* TYPES-BEGIN id=63 */
struct p63_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=63 */
/* PROG-BEGIN id=63 name=aos_fill_fg */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_63(int32_t k)
{
    struct p63_s s[8];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 8; i++) {
        s[i].f = i;
        s[i].g = -i * 2;
    }
    x = s[k].f;
    SNAP(1, x);
    y = s[k].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=63 */
static void call_63(const arg_t *v) { prog_63((int32_t)v[0].i); }
static const prog_desc_t desc_63 = {
    63, "aos_fill_fg", call_63,
    1, {PS("k", 0LL, 7LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Field f in a first pass, field g in a second, descending pass. */
/* TYPES-BEGIN id=64 */
struct p64_s {
    int32_t f;
    int16_t g;
};
/* TYPES-END id=64 */
/* PROG-BEGIN id=64 name=aos_fill_f_then_g */
/* IN k 0 9 */
/* IN c 1 3 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_64(int32_t k, int32_t c)
{
    struct p64_s s[10];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 10; i++) {
        s[i].f = i * c;
    }
    for (i = 9; i >= 0; i--) {
        s[i].g = (int16_t)(s[i].f + 100);
    }
    x = s[k].f;
    SNAP(1, x);
    y = s[k].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=64 */
static void call_64(const arg_t *v) { prog_64((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_64 = {
    64, "aos_fill_f_then_g", call_64,
    2, {PS("k", 0LL, 9LL), PS("c", 1LL, 3LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Field f written everywhere, field g only below n; g is read only below n. */
/* TYPES-BEGIN id=65 */
struct p65_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=65 */
/* PROG-BEGIN id=65 name=aos_partial_g */
/* IN n 0 8 */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_65(int32_t n, int32_t k)
{
    struct p65_s s[8];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = -1;
    for (i = 0; i < 8; i++) {
        s[i].f = 8 - i;
    }
    for (i = 0; i < n; i++) {
        s[i].g = s[i].f * 3;
    }
    x = s[k].f;
    SNAP(1, x);
    if (k < n) {
        y = s[k].g;
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=65 */
static void call_65(const arg_t *v) { prog_65((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_65 = {
    65, "aos_partial_g", call_65,
    2, {PS("n", 0LL, 8LL), PS("k", 0LL, 7LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* A struct holding a counter and an array: t.a[i] filled up to n, t.n records the count. */
/* TYPES-BEGIN id=66 */
struct p66_t {
    int32_t n;
    int32_t a[6];
};
/* TYPES-END id=66 */
/* PROG-BEGIN id=66 name=aos_struct_with_array */
/* IN n 0 6 */
/* IN k 0 5 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_66(int32_t n, int32_t k)
{
    struct p66_t t;
    int32_t i = 0;
    int32_t x = -1;
    int32_t y = 0;
    t.n = 0;
    for (i = 0; i < n; i++) {
        t.a[i] = 50 + i;
        t.n = t.n + 1;
    }
    y = t.n;
    SNAP(1, y);
    if (k < t.n) {
        x = t.a[k];
        SNAP(2, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=66 */
static void call_66(const arg_t *v) { prog_66((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_66 = {
    66, "aos_struct_with_array", call_66,
    2, {PS("n", 0LL, 6LL), PS("k", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Array of structs each holding an array: s[i].a[j]. */
/* TYPES-BEGIN id=67 */
struct p67_s {
    int16_t tag;
    int32_t a[4];
};
/* TYPES-END id=67 */
/* PROG-BEGIN id=67 name=aos_array_in_aos */
/* IN p 0 4 */
/* IN q 0 3 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
/* OBS y int */
static void prog_67(int32_t p, int32_t q)
{
    struct p67_s s[5];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 5; i++) {
        s[i].tag = (int16_t)(i + 1);
        for (j = 0; j < 4; j++) {
            s[i].a[j] = i * 4 + j;
        }
    }
    x = s[p].a[q];
    SNAP(1, x);
    y = s[p].tag;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
    OBSERVE(3, y);
}
/* PROG-END id=67 */
static void call_67(const arg_t *v) { prog_67((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_67 = {
    67, "aos_array_in_aos", call_67,
    2, {PS("p", 0LL, 4LL), PS("q", 0LL, 3LL)},
    4, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Whole-struct assignment s[i] = tmp over a prefix of length n. */
/* TYPES-BEGIN id=68 */
struct p68_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=68 */
/* PROG-BEGIN id=68 name=aos_assign_tmp */
/* IN n 0 7 */
/* IN k 0 6 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_68(int32_t n, int32_t k)
{
    struct p68_s s[7];
    struct p68_s tmp;
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 7; i++) {
        s[i].f = 0;
        s[i].g = 0;
    }
    tmp.f = n + 1;
    tmp.g = -3;
    for (i = 0; i < n; i++) {
        s[i] = tmp;
    }
    x = s[k].f;
    SNAP(1, x);
    y = s[k].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=68 */
static void call_68(const arg_t *v) { prog_68((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_68 = {
    68, "aos_assign_tmp", call_68,
    2, {PS("n", 0LL, 7LL), PS("k", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Whole-struct assignment s[i] = s[j] between two parameter indices (possibly equal). */
/* TYPES-BEGIN id=69 */
struct p69_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=69 */
/* PROG-BEGIN id=69 name=aos_copy_ij */
/* IN i 0 5 */
/* IN j 0 5 */
/* OBS n int */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_69(int32_t i, int32_t j)
{
    struct p69_s s[6];
    int32_t n = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t z = 0;
    for (n = 0; n < 6; n++) {
        s[n].f = n * 10;
        s[n].g = n * 10 + 1;
    }
    s[i] = s[j];
    x = s[i].f;
    SNAP(1, x);
    y = s[j].g;
    SNAP(2, y);
    z = s[2].f;
    SNAP(3, z);
    /* EPILOGUE */
    OBSERVE(0, n);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, z);
}
/* PROG-END id=69 */
static void call_69(const arg_t *v) { prog_69((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_69 = {
    69, "aos_copy_ij", call_69,
    2, {PS("i", 0LL, 5LL), PS("j", 0LL, 5LL)},
    4, {{"n", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"z", K_INT, 0}}
};

/* Shifts an array of structs left by one with whole-struct assignments. */
/* TYPES-BEGIN id=70 */
struct p70_s {
    int32_t f;
    int8_t g;
};
/* TYPES-END id=70 */
/* PROG-BEGIN id=70 name=aos_shift_left */
/* IN k 0 6 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_70(int32_t k)
{
    struct p70_s s[7];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 7; i++) {
        s[i].f = i * i;
        s[i].g = (int8_t)(i - 3);
    }
    for (i = 0; i < 6; i++) {
        s[i] = s[i + 1];
    }
    x = s[k].f;
    SNAP(1, x);
    y = s[k].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=70 */
static void call_70(const arg_t *v) { prog_70((int32_t)v[0].i); }
static const prog_desc_t desc_70 = {
    70, "aos_shift_left", call_70,
    1, {PS("k", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Ascending s[i + 1] = s[i] from index n: element n is propagated to the end. */
/* TYPES-BEGIN id=71 */
struct p71_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=71 */
/* PROG-BEGIN id=71 name=aos_shift_right_overlap */
/* IN n 0 6 */
/* IN k 0 6 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_71(int32_t n, int32_t k)
{
    struct p71_s s[7];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 7; i++) {
        s[i].f = i + 20;
        s[i].g = 70 - i;
    }
    for (i = n; i < 6; i++) {
        s[i + 1] = s[i];
    }
    x = s[k].f;
    SNAP(1, x);
    y = s[k].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=71 */
static void call_71(const arg_t *v) { prog_71((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_71 = {
    71, "aos_shift_right_overlap", call_71,
    2, {PS("n", 0LL, 6LL), PS("k", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Copies s[p] into a local struct, updates a field, stores it into s[q]. */
/* TYPES-BEGIN id=72 */
struct p72_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=72 */
/* PROG-BEGIN id=72 name=aos_copy_then_update */
/* IN p 0 4 */
/* IN q 0 4 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_72(int32_t p, int32_t q)
{
    struct p72_s s[5];
    struct p72_s t;
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t z = 0;
    for (i = 0; i < 5; i++) {
        s[i].f = i;
        s[i].g = i + 5;
    }
    t = s[p];
    t.f += 100;
    s[q] = t;
    x = s[q].f;
    SNAP(1, x);
    y = s[p].f;
    SNAP(2, y);
    z = s[q].g;
    SNAP(3, z);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, z);
}
/* PROG-END id=72 */
static void call_72(const arg_t *v) { prog_72((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_72 = {
    72, "aos_copy_then_update", call_72,
    2, {PS("p", 0LL, 4LL), PS("q", 0LL, 4LL)},
    4, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"z", K_INT, 0}}
};

/* Swaps two elements through a temporary struct. */
/* TYPES-BEGIN id=73 */
struct p73_s {
    int16_t f;
    int16_t g;
};
/* TYPES-END id=73 */
/* PROG-BEGIN id=73 name=aos_swap */
/* IN i 0 4 */
/* IN j 0 4 */
/* IN k 0 4 */
/* OBS n int */
/* OBS x int */
/* OBS y int */
static void prog_73(int32_t i, int32_t j, int32_t k)
{
    struct p73_s s[5];
    struct p73_s tmp;
    int32_t n = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (n = 0; n < 5; n++) {
        s[n].f = (int16_t)(n * 3);
        s[n].g = (int16_t)(-n);
    }
    tmp = s[i];
    s[i] = s[j];
    s[j] = tmp;
    x = s[k].f;
    SNAP(1, x);
    y = s[k].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, n);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=73 */
static void call_73(const arg_t *v) { prog_73((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_73 = {
    73, "aos_swap", call_73,
    3, {PS("i", 0LL, 4LL), PS("j", 0LL, 4LL), PS("k", 0LL, 4LL)},
    3, {{"n", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Reverses an array of structs in place with two cursors. */
/* TYPES-BEGIN id=74 */
struct p74_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=74 */
/* PROG-BEGIN id=74 name=aos_reverse */
/* IN k 0 7 */
/* OBS lo int */
/* OBS hi int */
/* OBS x int */
static void prog_74(int32_t k)
{
    struct p74_s s[8];
    struct p74_s tmp;
    int32_t lo = 0;
    int32_t hi = 7;
    int32_t x = 0;
    for (lo = 0; lo < 8; lo++) {
        s[lo].f = lo;
        s[lo].g = lo * lo;
    }
    lo = 0;
    while (lo < hi) {
        tmp = s[lo];
        s[lo] = s[hi];
        s[hi] = tmp;
        lo++;
        hi--;
    }
    x = s[k].f * 100 + s[k].g;
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, lo);
    OBSERVE(1, hi);
    OBSERVE(2, x);
}
/* PROG-END id=74 */
static void call_74(const arg_t *v) { prog_74((int32_t)v[0].i); }
static const prog_desc_t desc_74 = {
    74, "aos_reverse", call_74,
    1, {PS("k", 0LL, 7LL)},
    3, {{"lo", K_INT, 0}, {"hi", K_INT, 0}, {"x", K_INT, 0}}
};

/* Array of structs holding a nested struct: s[i].p.x, s[i].p.y, s[i].w. */
/* TYPES-BEGIN id=75 */
struct p75_in {
    int32_t x;
    int32_t y;
};
struct p75_out {
    struct p75_in p;
    int32_t w;
};
/* TYPES-END id=75 */
/* PROG-BEGIN id=75 name=aos_nested_struct */
/* IN k 0 5 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_75(int32_t k)
{
    struct p75_out s[6];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t z = 0;
    for (i = 0; i < 6; i++) {
        s[i].p.x = i;
        s[i].p.y = 6 - i;
        s[i].w = s[i].p.x * s[i].p.y;
    }
    x = s[k].p.x;
    SNAP(1, x);
    y = s[k].p.y;
    SNAP(2, y);
    z = s[k].w;
    SNAP(3, z);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, z);
}
/* PROG-END id=75 */
static void call_75(const arg_t *v) { prog_75((int32_t)v[0].i); }
static const prog_desc_t desc_75 = {
    75, "aos_nested_struct", call_75,
    1, {PS("k", 0LL, 5LL)},
    4, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"z", K_INT, 0}}
};

/* Fields of four different widths (the struct has padding, which is never read). */
/* TYPES-BEGIN id=76 */
struct p76_s {
    uint8_t b;
    int16_t h;
    int32_t w;
    int64_t q;
};
/* TYPES-END id=76 */
/* PROG-BEGIN id=76 name=aos_mixed_field_types */
/* IN k 0 5 */
/* OBS i int */
/* OBS b uint */
/* OBS h int */
/* OBS w int */
/* OBS q long */
static void prog_76(int32_t k)
{
    struct p76_s s[6];
    int32_t i = 0;
    uint32_t b = 0U;
    int32_t h = 0;
    int32_t w = 0;
    int64_t q = 0LL;
    for (i = 0; i < 6; i++) {
        s[i].b = (uint8_t)(250 + i);
        s[i].h = (int16_t)(-1000 * i);
        s[i].w = 100000 * i;
        s[i].q = 5000000000LL * i;
    }
    b = s[k].b;
    SNAP(1, b);
    h = s[k].h;
    SNAP(2, h);
    w = s[k].w;
    SNAP(3, w);
    q = s[k].q;
    SNAP(4, q);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, b);
    OBSERVE(2, h);
    OBSERVE(3, w);
    OBSERVE(4, q);
}
/* PROG-END id=76 */
static void call_76(const arg_t *v) { prog_76((int32_t)v[0].i); }
static const prog_desc_t desc_76 = {
    76, "aos_mixed_field_types", call_76,
    1, {PS("k", 0LL, 5LL)},
    5, {{"i", K_INT, 0}, {"b", K_UINT, 0}, {"h", K_INT, 0}, {"w", K_INT, 0}, {"q", K_LONG, 0}}
};

/* After a clearing loop, f is written at even indices and g at odd ones. */
/* TYPES-BEGIN id=77 */
struct p77_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=77 */
/* PROG-BEGIN id=77 name=aos_field_stride */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_77(int32_t k)
{
    struct p77_s s[10];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 10; i++) {
        s[i].f = 0;
        s[i].g = 0;
    }
    for (i = 0; i < 10; i += 2) {
        s[i].f = i + 1;
    }
    for (i = 1; i < 10; i += 2) {
        s[i].g = -i;
    }
    x = s[k].f;
    SNAP(1, x);
    y = s[k].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=77 */
static void call_77(const arg_t *v) { prog_77((int32_t)v[0].i); }
static const prog_desc_t desc_77 = {
    77, "aos_field_stride", call_77,
    1, {PS("k", 0LL, 9LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Searches the index of the smallest f, then reads g at that index. */
/* TYPES-BEGIN id=78 */
struct p78_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=78 */
/* PROG-BEGIN id=78 name=aos_min_search */
/* IN c 0 8 */
/* OBS i int */
/* OBS best int */
/* OBS x int */
static void prog_78(int32_t c)
{
    struct p78_s s[9];
    int32_t i = 0;
    int32_t best = 0;
    int32_t x = 0;
    for (i = 0; i < 9; i++) {
        s[i].f = (i - c) * (i - c);
        s[i].g = i * 11;
    }
    for (i = 1; i < 9; i++) {
        if (s[i].f < s[best].f) {
            best = i;
        }
    }
    x = s[best].g;
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, best);
    OBSERVE(2, x);
}
/* PROG-END id=78 */
static void call_78(const arg_t *v) { prog_78((int32_t)v[0].i); }
static const prog_desc_t desc_78 = {
    78, "aos_min_search", call_78,
    1, {PS("c", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"best", K_INT, 0}, {"x", K_INT, 0}}
};

/* Field writes through a pointer to one element (p->f, p->g). */
/* TYPES-BEGIN id=79 */
struct p79_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=79 */
/* PROG-BEGIN id=79 name=aos_arrow */
/* IN k 0 5 */
/* IN j 0 5 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_79(int32_t k, int32_t j)
{
    struct p79_s s[6];
    struct p79_s *p = &s[k];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 6; i++) {
        s[i].f = 1;
        s[i].g = 2;
    }
    p->f = 30 + k;
    p->g = p->f + s[j].g;
    x = s[j].f;
    SNAP(1, x);
    y = s[k].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=79 */
static void call_79(const arg_t *v) { prog_79((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_79 = {
    79, "aos_arrow", call_79,
    2, {PS("k", 0LL, 5LL), PS("j", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* A struct holding a 3x4 matrix: t.m[i][j]. */
/* TYPES-BEGIN id=80 */
struct p80_t {
    int32_t rows;
    int32_t m[3][4];
};
/* TYPES-END id=80 */
/* PROG-BEGIN id=80 name=aos_matrix_in_struct */
/* IN r 0 2 */
/* IN c 0 3 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_80(int32_t r, int32_t c)
{
    struct p80_t t;
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    t.rows = 3;
    for (i = 0; i < t.rows; i++) {
        for (j = 0; j < 4; j++) {
            t.m[i][j] = (i + 1) * 100 - j;
        }
    }
    x = t.m[r][c];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=80 */
static void call_80(const arg_t *v) { prog_80((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_80 = {
    80, "aos_matrix_in_struct", call_80,
    2, {PS("r", 0LL, 2LL), PS("c", 0LL, 3LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Copies a prefix of an array of structs into another one, element by element. */
/* TYPES-BEGIN id=81 */
struct p81_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=81 */
/* PROG-BEGIN id=81 name=aos_array_copy_loop */
/* IN n 0 6 */
/* IN k 0 5 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_81(int32_t n, int32_t k)
{
    struct p81_s a[6];
    struct p81_s b[6];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 6; i++) {
        a[i].f = i + 1;
        a[i].g = (i + 1) * (i + 1);
        b[i].f = 0;
        b[i].g = 0;
    }
    for (i = 0; i < n; i++) {
        b[i] = a[i];
    }
    x = b[k].f;
    SNAP(1, x);
    y = b[k].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=81 */
static void call_81(const arg_t *v) { prog_81((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_81 = {
    81, "aos_array_copy_loop", call_81,
    2, {PS("n", 0LL, 6LL), PS("k", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Running sum across elements: s[i].g = s[i - 1].g + s[i].f. */
/* TYPES-BEGIN id=82 */
struct p82_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=82 */
/* PROG-BEGIN id=82 name=aos_accumulate_field */
/* IN c -2 2 */
/* OBS i int */
/* OBS x int */
static void prog_82(int32_t c)
{
    struct p82_s s[9];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 9; i++) {
        s[i].f = c * i + 1;
    }
    s[0].g = s[0].f;
    for (i = 1; i < 9; i++) {
        s[i].g = s[i - 1].g + s[i].f;
        x = s[i].g;
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=82 */
static void call_82(const arg_t *v) { prog_82((int32_t)v[0].i); }
static const prog_desc_t desc_82 = {
    82, "aos_accumulate_field", call_82,
    1, {PS("c", -2LL, 2LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* 8-bit index wrapping over a 256-element array of structs. */
/* TYPES-BEGIN id=83 */
struct p83_s {
    int16_t f;
    int16_t g;
};
/* TYPES-END id=83 */
/* PROG-BEGIN id=83 name=aos_idx_uchar */
/* IN k 0 255 */
/* OBS j uint */
/* OBS x int */
/* OBS y int */
static void prog_83(uint8_t k)
{
    struct p83_s s[256];
    uint8_t j = 128;
    int32_t x = 0;
    int32_t y = 0;
    do {
        s[j].f = (int16_t)(j - 128);
        s[j].g = (int16_t)(j * 3);
        j++;
    } while (j != 128);
    x = s[k].f;
    SNAP(1, x);
    j = (uint8_t)(k - 1);
    y = s[j].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, j);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=83 */
static void call_83(const arg_t *v) { prog_83((uint8_t)v[0].u); }
static const prog_desc_t desc_83 = {
    83, "aos_idx_uchar", call_83,
    1, {PU("k", 0ULL, 255ULL)},
    3, {{"j", K_UINT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Whole-struct copy of a struct holding an array, then an update of one cell of the copy. */
/* TYPES-BEGIN id=84 */
struct p84_t {
    int32_t a[5];
    int32_t n;
};
/* TYPES-END id=84 */
/* PROG-BEGIN id=84 name=aos_struct_array_member_copy */
/* IN k 0 4 */
/* IN j 0 4 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_84(int32_t k, int32_t j)
{
    struct p84_t u;
    struct p84_t v;
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t z = 0;
    for (i = 0; i < 5; i++) {
        u.a[i] = i + 60;
    }
    u.n = 5;
    v = u;
    v.a[k] = -1;
    v.n = k;
    x = u.a[j];
    SNAP(1, x);
    y = v.a[j];
    SNAP(2, y);
    z = v.n + u.n;
    SNAP(3, z);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, z);
}
/* PROG-END id=84 */
static void call_84(const arg_t *v) { prog_84((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_84 = {
    84, "aos_struct_array_member_copy", call_84,
    2, {PS("k", 0LL, 4LL), PS("j", 0LL, 4LL)},
    4, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"z", K_INT, 0}}
};

/* ========================================================================
   Family disj: discriminated (tagged) structs (ids 85 to 102)
   ======================================================================== */

/* The tag is a constant chosen by a branch; val means different things under each tag. */
/* TYPES-BEGIN id=85 */
struct p85_d {
    int32_t tag;
    int32_t val;
};
/* TYPES-END id=85 */
/* PROG-BEGIN id=85 name=disj_tag_const */
/* IN c 0 1 */
/* IN v 0 9 */
/* OBS x int */
/* OBS y int */
static void prog_85(int32_t c, int32_t v)
{
    struct p85_d d;
    int32_t x = 0;
    int32_t y = 0;
    if (c != 0) {
        d.tag = 1;
        d.val = v + 10;
    } else {
        d.tag = 2;
        d.val = -v;
    }
    if (d.tag == 1) {
        x = d.val - 10;
        SNAP(1, x);
    } else {
        x = -d.val;
        SNAP(2, x);
    }
    y = d.tag;
    SNAP(3, y);
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, y);
}
/* PROG-END id=85 */
static void call_85(const arg_t *v) { prog_85((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_85 = {
    85, "disj_tag_const", call_85,
    2, {PS("c", 0LL, 1LL), PS("v", 0LL, 9LL)},
    2, {{"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* A strong update changes the tag and the dependent field of a single struct. */
/* TYPES-BEGIN id=86 */
struct p86_d {
    int32_t tag;
    int32_t val;
};
/* TYPES-END id=86 */
/* PROG-BEGIN id=86 name=disj_tag_strong_update */
/* IN c 0 2 */
/* OBS x int */
/* OBS y int */
static void prog_86(int32_t c)
{
    struct p86_d d;
    int32_t x = 0;
    int32_t y = 0;
    d.tag = 1;
    d.val = 5;
    if (c == 1) {
        d.tag = 2;
        d.val = 50;
    }
    if (c == 2) {
        d.tag = 3;
    }
    x = d.tag;
    SNAP(1, x);
    y = d.val;
    SNAP(2, y);
    if (d.tag == 2) {
        y = d.val / 10;
        SNAP(3, y);
    }
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, y);
}
/* PROG-END id=86 */
static void call_86(const arg_t *v) { prog_86((int32_t)v[0].i); }
static const prog_desc_t desc_86 = {
    86, "disj_tag_strong_update", call_86,
    1, {PS("c", 0LL, 2LL)},
    2, {{"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Array of tagged structs: tag i % 3, val range depends on the tag. */
/* TYPES-BEGIN id=87 */
struct p87_d {
    int32_t tag;
    int32_t val;
};
/* TYPES-END id=87 */
/* PROG-BEGIN id=87 name=disj_array_tags */
/* IN k 0 11 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_87(int32_t k)
{
    struct p87_d s[12];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 12; i++) {
        s[i].tag = i % 3;
        if (s[i].tag == 0) {
            s[i].val = 100 + i;
        } else if (s[i].tag == 1) {
            s[i].val = -i;
        } else {
            s[i].val = 0;
        }
    }
    x = s[k].tag;
    SNAP(1, x);
    if (s[k].tag == 0) {
        y = s[k].val;
        SNAP(2, y);
    } else if (s[k].tag == 1) {
        y = s[k].val;
        SNAP(3, y);
    } else {
        y = s[k].val;
        SNAP(4, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=87 */
static void call_87(const arg_t *v) { prog_87((int32_t)v[0].i); }
static const prog_desc_t desc_87 = {
    87, "disj_array_tags", call_87,
    1, {PS("k", 0LL, 11LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* A write through a parameter index may or may not hit the element read afterwards. */
/* TYPES-BEGIN id=88 */
struct p88_d {
    int32_t tag;
    int32_t val;
};
/* TYPES-END id=88 */
/* PROG-BEGIN id=88 name=disj_weak_update */
/* IN j 0 7 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_88(int32_t j)
{
    struct p88_d s[8];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 8; i++) {
        s[i].tag = 0;
        s[i].val = 0;
    }
    s[j].tag = 1;
    s[j].val = 99;
    x = s[3].tag;
    SNAP(1, x);
    y = s[3].val;
    SNAP(2, y);
    if (s[3].tag == 1) {
        y = s[3].val + 1;
        SNAP(3, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=88 */
static void call_88(const arg_t *v) { prog_88((int32_t)v[0].i); }
static const prog_desc_t desc_88 = {
    88, "disj_weak_update", call_88,
    1, {PS("j", 0LL, 7LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* A loop retags the elements below n whose tag is 0 and gives them a value. */
/* TYPES-BEGIN id=89 */
struct p89_d {
    int32_t tag;
    int32_t val;
};
/* TYPES-END id=89 */
/* PROG-BEGIN id=89 name=disj_weak_update_loop */
/* IN n 0 9 */
/* IN k 0 8 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_89(int32_t n, int32_t k)
{
    struct p89_d s[9];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 9; i++) {
        s[i].tag = i % 2;
        s[i].val = -1;
    }
    for (i = 0; i < n; i++) {
        if (s[i].tag == 0) {
            s[i].tag = 2;
            s[i].val = i * 5;
        }
    }
    x = s[k].tag;
    SNAP(1, x);
    y = s[k].val;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=89 */
static void call_89(const arg_t *v) { prog_89((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_89 = {
    89, "disj_weak_update_loop", call_89,
    2, {PS("n", 0LL, 9LL), PS("k", 0LL, 8LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Three-state machine in one struct; the loop rewrites the tag at every step. */
/* TYPES-BEGIN id=90 */
struct p90_m {
    int32_t state;
    int32_t acc;
};
/* TYPES-END id=90 */
/* PROG-BEGIN id=90 name=disj_state_machine */
/* IN n 0 14 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_90(int32_t n)
{
    struct p90_m m;
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    m.state = 0;
    m.acc = 1;
    for (i = 0; i < n; i++) {
        if (m.state == 0) {
            m.state = 1;
            m.acc = m.acc + 1;
        } else if (m.state == 1) {
            m.state = 2;
            m.acc = m.acc * 2;
        } else {
            m.state = 0;
            m.acc = m.acc - 3;
        }
        x = m.state;
        SNAP(1, x);
        y = m.acc;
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
    90, "disj_state_machine", call_90,
    1, {PS("n", 0LL, 14LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Four machines with different start states advanced together (nested loops). */
/* TYPES-BEGIN id=91 */
struct p91_m {
    int32_t state;
    int32_t steps;
};
/* TYPES-END id=91 */
/* PROG-BEGIN id=91 name=disj_state_machine_array */
/* IN n 0 6 */
/* IN k 0 3 */
/* OBS r int */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_91(int32_t n, int32_t k)
{
    struct p91_m m[4];
    int32_t r = 0;
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 4; i++) {
        m[i].state = i % 3;
        m[i].steps = 0;
    }
    for (r = 0; r < n; r++) {
        for (i = 0; i < 4; i++) {
            if (m[i].state == 2) {
                m[i].state = 0;
            } else {
                m[i].state = m[i].state + 1;
                m[i].steps = m[i].steps + 1;
            }
        }
    }
    x = m[k].state;
    SNAP(1, x);
    y = m[k].steps;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, i);
    OBSERVE(2, x);
    OBSERVE(3, y);
}
/* PROG-END id=91 */
static void call_91(const arg_t *v) { prog_91((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_91 = {
    91, "disj_state_machine_array", call_91,
    2, {PS("n", 0LL, 6LL), PS("k", 0LL, 3LL)},
    4, {{"r", K_INT, 0}, {"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* kind 0 means len is meaningful, kind 1 means cap is; the other field is never written. */
/* TYPES-BEGIN id=92 */
struct p92_d {
    int32_t kind;
    int32_t len;
    int32_t cap;
};
/* TYPES-END id=92 */
/* PROG-BEGIN id=92 name=disj_guarded_field */
/* IN sel 0 1 */
/* IN v 1 8 */
/* OBS x int */
static void prog_92(int32_t sel, int32_t v)
{
    struct p92_d d;
    int32_t x = 0;
    d.kind = sel;
    if (d.kind == 0) {
        d.len = v;
    } else {
        d.cap = v * 16;
    }
    if (d.kind == 0) {
        x = d.len;
        SNAP(1, x);
    } else {
        x = d.cap;
        SNAP(2, x);
    }
    /* EPILOGUE */
    OBSERVE(0, x);
}
/* PROG-END id=92 */
static void call_92(const arg_t *v) { prog_92((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_92 = {
    92, "disj_guarded_field", call_92,
    2, {PS("sel", 0LL, 1LL), PS("v", 1LL, 8LL)},
    1, {{"x", K_INT, 0}}
};

/* Array of structs with a kind field and a union payload read through the member written. */
/* TYPES-BEGIN id=93 */
union p93_v {
    int32_t i;
    uint32_t u;
};
struct p93_d {
    int32_t kind;
    union p93_v v;
};
/* TYPES-END id=93 */
/* PROG-BEGIN id=93 name=disj_tag_union */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
/* OBS u uint */
static void prog_93(int32_t k)
{
    struct p93_d s[8];
    int32_t i = 0;
    int32_t x = 0;
    uint32_t u = 0U;
    for (i = 0; i < 8; i++) {
        if (i % 2 == 0) {
            s[i].kind = 0;
            s[i].v.i = -i - 1;
        } else {
            s[i].kind = 1;
            s[i].v.u = 4000000000U + (uint32_t)i;
        }
    }
    if (s[k].kind == 0) {
        x = s[k].v.i;
        SNAP(1, x);
    } else {
        u = s[k].v.u;
        SNAP(2, u);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, u);
}
/* PROG-END id=93 */
static void call_93(const arg_t *v) { prog_93((int32_t)v[0].i); }
static const prog_desc_t desc_93 = {
    93, "disj_tag_union", call_93,
    1, {PS("k", 0LL, 7LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"u", K_UINT, 0}}
};

/* A second loop rewrites every tag 1 into tag 2 and negates the value. */
/* TYPES-BEGIN id=94 */
struct p94_d {
    int8_t tag;
    int32_t val;
};
/* TYPES-END id=94 */
/* PROG-BEGIN id=94 name=disj_retag_all */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_94(int32_t k)
{
    struct p94_d s[10];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 10; i++) {
        s[i].tag = (int8_t)(i % 2);
        s[i].val = i + 1;
    }
    for (i = 0; i < 10; i++) {
        if (s[i].tag == 1) {
            s[i].tag = 2;
            s[i].val = -s[i].val;
        }
    }
    x = s[k].tag;
    SNAP(1, x);
    y = s[k].val;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=94 */
static void call_94(const arg_t *v) { prog_94((int32_t)v[0].i); }
static const prog_desc_t desc_94 = {
    94, "disj_retag_all", call_94,
    1, {PS("k", 0LL, 9LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Tags of the prefix of length n rewritten from 7 to 8, with a matching value change. */
/* TYPES-BEGIN id=95 */
struct p95_d {
    int32_t tag;
    int32_t val;
};
/* TYPES-END id=95 */
/* PROG-BEGIN id=95 name=disj_retag_prefix */
/* IN n 0 8 */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_95(int32_t n, int32_t k)
{
    struct p95_d s[8];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 8; i++) {
        s[i].tag = 7;
        s[i].val = 70;
    }
    for (i = 0; i < n; i++) {
        s[i].tag = 8;
        s[i].val = 80 + i;
    }
    x = s[k].tag;
    SNAP(1, x);
    y = s[k].val - s[k].tag * 10;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=95 */
static void call_95(const arg_t *v) { prog_95((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_95 = {
    95, "disj_retag_prefix", call_95,
    2, {PS("n", 0LL, 8LL), PS("k", 0LL, 7LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* The tag is the parameter itself; the value is read only under one tag. */
/* TYPES-BEGIN id=96 */
struct p96_d {
    int32_t tag;
    int32_t val;
};
/* TYPES-END id=96 */
/* PROG-BEGIN id=96 name=disj_tag_from_param */
/* IN p 0 3 */
/* OBS x int */
/* OBS y int */
static void prog_96(int32_t p)
{
    struct p96_d d;
    int32_t x = -1;
    int32_t y = 0;
    d.tag = p;
    d.val = p * p + 1;
    if (d.tag == 2) {
        x = d.val;
        SNAP(1, x);
    }
    if (d.tag != 0) {
        y = 100 / d.tag;
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, y);
}
/* PROG-END id=96 */
static void call_96(const arg_t *v) { prog_96((int32_t)v[0].i); }
static const prog_desc_t desc_96 = {
    96, "disj_tag_from_param", call_96,
    1, {PS("p", 0LL, 3LL)},
    2, {{"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Two fields kept at distance one in every branch; their difference is read at the end. */
/* TYPES-BEGIN id=97 */
struct p97_d {
    int32_t lo;
    int32_t hi;
};
/* TYPES-END id=97 */
/* PROG-BEGIN id=97 name=disj_correlated_fields */
/* IN c 0 3 */
/* OBS z int */
/* OBS x int */
static void prog_97(int32_t c)
{
    struct p97_d d;
    int32_t z = 0;
    int32_t x = 0;
    if (c == 0) {
        d.lo = 0;
        d.hi = 1;
    } else if (c == 1) {
        d.lo = 10;
        d.hi = 11;
    } else {
        d.lo = -5 * c;
        d.hi = d.lo + 1;
    }
    x = d.lo;
    SNAP(1, x);
    z = d.hi - d.lo;
    SNAP(2, z);
    /* EPILOGUE */
    OBSERVE(0, z);
    OBSERVE(1, x);
}
/* PROG-END id=97 */
static void call_97(const arg_t *v) { prog_97((int32_t)v[0].i); }
static const prog_desc_t desc_97 = {
    97, "disj_correlated_fields", call_97,
    1, {PS("c", 0LL, 3LL)},
    2, {{"z", K_INT, 0}, {"x", K_INT, 0}}
};

/* The tag toggles between 0 and 1 at every iteration; the value is set according to it. */
/* TYPES-BEGIN id=98 */
struct p98_d {
    int32_t tag;
    int32_t val;
};
/* TYPES-END id=98 */
/* PROG-BEGIN id=98 name=disj_tag_toggle_loop */
/* IN n 0 11 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_98(int32_t n)
{
    struct p98_d d;
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    d.tag = 0;
    d.val = 1000;
    for (i = 0; i < n; i++) {
        if (d.tag == 0) {
            d.tag = 1;
            d.val = i;
        } else {
            d.tag = 0;
            d.val = 1000 + i;
        }
    }
    x = d.tag;
    SNAP(1, x);
    y = d.val;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=98 */
static void call_98(const arg_t *v) { prog_98((int32_t)v[0].i); }
static const prog_desc_t desc_98 = {
    98, "disj_tag_toggle_loop", call_98,
    1, {PS("n", 0LL, 11LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Counts the elements carrying the tag t. */
/* TYPES-BEGIN id=99 */
struct p99_d {
    int32_t tag;
    int32_t val;
};
/* TYPES-END id=99 */
/* PROG-BEGIN id=99 name=disj_count_by_tag */
/* IN t 0 4 */
/* OBS i int */
/* OBS cnt int */
static void prog_99(int32_t t)
{
    struct p99_d s[14];
    int32_t i = 0;
    int32_t cnt = 0;
    for (i = 0; i < 14; i++) {
        s[i].tag = (i * i) % 4;
        s[i].val = i;
    }
    for (i = 0; i < 14; i++) {
        if (s[i].tag == t) {
            cnt++;
            SNAP(1, cnt);
        }
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, cnt);
}
/* PROG-END id=99 */
static void call_99(const arg_t *v) { prog_99((int32_t)v[0].i); }
static const prog_desc_t desc_99 = {
    99, "disj_count_by_tag", call_99,
    1, {PS("t", 0LL, 4LL)},
    2, {{"i", K_INT, 0}, {"cnt", K_INT, 0}}
};

/* Option-like elements: v is written only where has is 1, and read only there. */
/* TYPES-BEGIN id=100 */
struct p100_o {
    int32_t has;
    int32_t v;
};
/* TYPES-END id=100 */
/* PROG-BEGIN id=100 name=disj_option */
/* IN m 2 4 */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_100(int32_t m, int32_t k)
{
    struct p100_o s[10];
    int32_t i = 0;
    int32_t x = -1;
    int32_t y = 0;
    for (i = 0; i < 10; i++) {
        if (i % m == 0) {
            s[i].has = 1;
            s[i].v = i * 9;
        } else {
            s[i].has = 0;
        }
    }
    y = s[k].has;
    SNAP(1, y);
    if (s[k].has == 1) {
        x = s[k].v;
        SNAP(2, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=100 */
static void call_100(const arg_t *v) { prog_100((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_100 = {
    100, "disj_option", call_100,
    2, {PS("m", 2LL, 4LL), PS("k", 0LL, 9LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Two writes through parameter indices with different tags; the second wins on a clash. */
/* TYPES-BEGIN id=101 */
struct p101_d {
    int32_t tag;
    int32_t val;
};
/* TYPES-END id=101 */
/* PROG-BEGIN id=101 name=disj_weak_update_two */
/* IN i 0 5 */
/* IN j 0 5 */
/* OBS n int */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_101(int32_t i, int32_t j)
{
    struct p101_d s[6];
    int32_t n = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t z = 0;
    for (n = 0; n < 6; n++) {
        s[n].tag = 0;
        s[n].val = n;
    }
    s[i].tag = 1;
    s[i].val = 10;
    s[j].tag = 2;
    s[j].val = 20;
    x = s[i].tag;
    SNAP(1, x);
    y = s[i].val;
    SNAP(2, y);
    z = s[0].tag * 100 + s[0].val;
    SNAP(3, z);
    /* EPILOGUE */
    OBSERVE(0, n);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, z);
}
/* PROG-END id=101 */
static void call_101(const arg_t *v) { prog_101((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_101 = {
    101, "disj_weak_update_two", call_101,
    2, {PS("i", 0LL, 5LL), PS("j", 0LL, 5LL)},
    4, {{"n", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"z", K_INT, 0}}
};

/* Finds the first element with tag t, leaves the loop by break, and retags it. */
/* TYPES-BEGIN id=102 */
struct p102_d {
    int32_t tag;
    int32_t val;
};
/* TYPES-END id=102 */
/* PROG-BEGIN id=102 name=disj_tag_break */
/* IN t 0 3 */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_102(int32_t t, int32_t k)
{
    struct p102_d s[8];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 8; i++) {
        s[i].tag = (i + 1) % 3;
        s[i].val = i * 2;
    }
    for (i = 0; i < 8; i++) {
        if (s[i].tag == t) {
            break;
        }
    }
    if (i < 8) {
        s[i].tag = 9;
        s[i].val = s[i].val + 1;
    }
    x = s[k].tag;
    SNAP(1, x);
    y = s[k].val;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=102 */
static void call_102(const arg_t *v) { prog_102((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_102 = {
    102, "disj_tag_break", call_102,
    2, {PS("t", 0LL, 3LL), PS("k", 0LL, 7LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* ========================================================================
   Family pun: unions and defined type punning (ids 103 to 116)
   ======================================================================== */

/* Writes the int member of a union, reads the unsigned member of the same size. */
/* TYPES-BEGIN id=103 */
union p103_w {
    int32_t i;
    uint32_t u;
};
/* TYPES-END id=103 */
/* PROG-BEGIN id=103 name=pun_int_uint */
/* IN v -128 127 */
/* OBS x uint */
static void prog_103(int32_t v)
{
    union p103_w w;
    uint32_t x = 0U;
    w.i = v * 1000;
    x = w.u;
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, x);
}
/* PROG-END id=103 */
static void call_103(const arg_t *v) { prog_103((int32_t)v[0].i); }
static const prog_desc_t desc_103 = {
    103, "pun_int_uint", call_103,
    1, {PS("v", -128LL, 127LL)},
    1, {{"x", K_UINT, 0}}
};

/* Writes the unsigned member (a byte replicated four times), reads the int member. */
/* TYPES-BEGIN id=104 */
union p104_w {
    int32_t i;
    uint32_t u;
};
/* TYPES-END id=104 */
/* PROG-BEGIN id=104 name=pun_uint_int */
/* IN v 0 255 */
/* OBS x int */
static void prog_104(uint32_t v)
{
    union p104_w w;
    int32_t x = 0;
    w.u = v * 16843009U;
    x = w.i;
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, x);
}
/* PROG-END id=104 */
static void call_104(const arg_t *v) { prog_104((uint32_t)v[0].u); }
static const prog_desc_t desc_104 = {
    104, "pun_uint_int", call_104,
    1, {PU("v", 0ULL, 255ULL)},
    1, {{"x", K_INT, 0}}
};

/* 64-bit signed and unsigned members. */
/* TYPES-BEGIN id=105 */
union p105_w {
    int64_t i;
    uint64_t u;
};
/* TYPES-END id=105 */
/* PROG-BEGIN id=105 name=pun_long_ulong */
/* IN v -40 40 */
/* OBS x ulong */
/* OBS y long */
static void prog_105(int64_t v)
{
    union p105_w w;
    uint64_t x = 0ULL;
    int64_t y = 0LL;
    w.i = v * 4294967297LL;
    x = w.u;
    SNAP(1, x);
    w.u = x + 9223372036854775808ULL;
    y = w.i;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, y);
}
/* PROG-END id=105 */
static void call_105(const arg_t *v) { prog_105((int64_t)v[0].i); }
static const prog_desc_t desc_105 = {
    105, "pun_long_ulong", call_105,
    1, {PS("v", -40LL, 40LL)},
    2, {{"x", K_ULONG, 0}, {"y", K_LONG, 0}}
};

/* Reads the four bytes of an int through a pointer to unsigned 8-bit (little endian). */
/* PROG-BEGIN id=106 name=pun_bytes_of_int */
/* IN v -20 20 */
/* OBS j int */
/* OBS x uint */
static void prog_106(int32_t v)
{
    int32_t w = v * 65537;
    uint8_t *p = (uint8_t *)&w;
    int32_t j = 0;
    uint32_t x = 0U;
    for (j = 0; j < 4; j++) {
        x = p[j];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, j);
    OBSERVE(1, x);
}
/* PROG-END id=106 */
static void call_106(const arg_t *v) { prog_106((int32_t)v[0].i); }
static const prog_desc_t desc_106 = {
    106, "pun_bytes_of_int", call_106,
    1, {PS("v", -20LL, 20LL)},
    2, {{"j", K_INT, 0}, {"x", K_UINT, 0}}
};

/* Union of a 32-bit unsigned and four bytes: writes the word, reads byte k. */
/* TYPES-BEGIN id=107 */
union p107_w {
    uint32_t u;
    uint8_t b[4];
};
/* TYPES-END id=107 */
/* PROG-BEGIN id=107 name=pun_union_bytes */
/* IN v 0 60 */
/* IN k 0 3 */
/* OBS x uint */
static void prog_107(uint32_t v, int32_t k)
{
    union p107_w w;
    uint32_t x = 0U;
    w.u = v * 69069U + 305419896U;
    x = w.b[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, x);
}
/* PROG-END id=107 */
static void call_107(const arg_t *v) { prog_107((uint32_t)v[0].u, (int32_t)v[1].i); }
static const prog_desc_t desc_107 = {
    107, "pun_union_bytes", call_107,
    2, {PU("v", 0ULL, 60ULL), PS("k", 0LL, 3LL)},
    1, {{"x", K_UINT, 0}}
};

/* Writes the four bytes one by one in a loop, then reads the whole word. */
/* TYPES-BEGIN id=108 */
union p108_w {
    uint32_t u;
    uint8_t b[4];
};
/* TYPES-END id=108 */
/* PROG-BEGIN id=108 name=pun_bytes_write_then_word */
/* IN v 0 255 */
/* OBS i int */
/* OBS x uint */
static void prog_108(uint32_t v)
{
    union p108_w w;
    int32_t i = 0;
    uint32_t x = 0U;
    for (i = 0; i < 4; i++) {
        w.b[i] = (uint8_t)(v + (uint32_t)i * 85U);
    }
    x = w.u;
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=108 */
static void call_108(const arg_t *v) { prog_108((uint32_t)v[0].u); }
static const prog_desc_t desc_108 = {
    108, "pun_bytes_write_then_word", call_108,
    1, {PU("v", 0ULL, 255ULL)},
    2, {{"i", K_INT, 0}, {"x", K_UINT, 0}}
};

/* Array of unions written through the signed member, read through the unsigned one. */
/* TYPES-BEGIN id=109 */
union p109_w {
    int32_t i;
    uint32_t u;
};
/* TYPES-END id=109 */
/* PROG-BEGIN id=109 name=pun_array_of_unions */
/* IN k 0 5 */
/* OBS i int */
/* OBS x uint */
/* OBS y int */
static void prog_109(int32_t k)
{
    union p109_w arr[6];
    int32_t i = 0;
    uint32_t x = 0U;
    int32_t y = 0;
    for (i = 0; i < 6; i++) {
        arr[i].i = -i;
    }
    x = arr[k].u;
    SNAP(1, x);
    arr[k].u = x >> 1;
    y = arr[k].i;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=109 */
static void call_109(const arg_t *v) { prog_109((int32_t)v[0].i); }
static const prog_desc_t desc_109 = {
    109, "pun_array_of_unions", call_109,
    1, {PS("k", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"x", K_UINT, 0}, {"y", K_INT, 0}}
};

/* Union of a 32-bit unsigned and two 16-bit halves: writes the word, reads the halves. */
/* TYPES-BEGIN id=110 */
union p110_w {
    uint32_t u;
    uint16_t h[2];
};
/* TYPES-END id=110 */
/* PROG-BEGIN id=110 name=pun_halves */
/* IN v 0 80 */
/* OBS lo uint */
/* OBS hi uint */
/* OBS x uint */
static void prog_110(uint32_t v)
{
    union p110_w w;
    uint32_t lo = 0U;
    uint32_t hi = 0U;
    uint32_t x = 0U;
    w.u = v * 1103515245U + 12345U;
    lo = w.h[0];
    SNAP(1, lo);
    hi = w.h[1];
    SNAP(2, hi);
    w.h[1] = 0;
    x = w.u;
    SNAP(3, x);
    /* EPILOGUE */
    OBSERVE(0, lo);
    OBSERVE(1, hi);
    OBSERVE(2, x);
}
/* PROG-END id=110 */
static void call_110(const arg_t *v) { prog_110((uint32_t)v[0].u); }
static const prog_desc_t desc_110 = {
    110, "pun_halves", call_110,
    1, {PU("v", 0ULL, 80ULL)},
    3, {{"lo", K_UINT, 0}, {"hi", K_UINT, 0}, {"x", K_UINT, 0}}
};

/* 16-bit signed and unsigned members. */
/* TYPES-BEGIN id=111 */
union p111_w {
    int16_t s;
    uint16_t u;
};
/* TYPES-END id=111 */
/* PROG-BEGIN id=111 name=pun_i16_u16 */
/* IN v -100 100 */
/* OBS x uint */
/* OBS y int */
static void prog_111(int32_t v)
{
    union p111_w w;
    uint32_t x = 0U;
    int32_t y = 0;
    w.s = (int16_t)(v * 300);
    x = w.u;
    SNAP(1, x);
    w.u = (uint16_t)(x ^ 32768U);
    y = w.s;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, y);
}
/* PROG-END id=111 */
static void call_111(const arg_t *v) { prog_111((int32_t)v[0].i); }
static const prog_desc_t desc_111 = {
    111, "pun_i16_u16", call_111,
    1, {PS("v", -100LL, 100LL)},
    2, {{"x", K_UINT, 0}, {"y", K_INT, 0}}
};

/* Writes the word, replaces byte k through the byte view, reads the word again. */
/* TYPES-BEGIN id=112 */
union p112_w {
    uint32_t u;
    uint8_t b[4];
};
/* TYPES-END id=112 */
/* PROG-BEGIN id=112 name=pun_byte_modify */
/* IN k 0 3 */
/* IN v 0 40 */
/* OBS x uint */
static void prog_112(int32_t k, uint32_t v)
{
    union p112_w w;
    uint32_t x = 0U;
    w.u = 16909060U + v * 16843009U;
    w.b[k] = 255;
    x = w.u;
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, x);
}
/* PROG-END id=112 */
static void call_112(const arg_t *v) { prog_112((int32_t)v[0].i, (uint32_t)v[1].u); }
static const prog_desc_t desc_112 = {
    112, "pun_byte_modify", call_112,
    2, {PS("k", 0LL, 3LL), PU("v", 0ULL, 40ULL)},
    1, {{"x", K_UINT, 0}}
};

/* Arrays of signed and unsigned bytes sharing storage: signed writes, unsigned reads. */
/* TYPES-BEGIN id=113 */
union p113_w {
    int8_t s[6];
    uint8_t u[6];
};
/* TYPES-END id=113 */
/* PROG-BEGIN id=113 name=pun_i8_u8_array */
/* IN c -6 6 */
/* OBS i int */
/* OBS x uint */
static void prog_113(int32_t c)
{
    union p113_w w;
    int32_t i = 0;
    uint32_t x = 0U;
    for (i = 0; i < 6; i++) {
        w.s[i] = (int8_t)(c * (i + 1));
    }
    for (i = 0; i < 6; i++) {
        x = w.u[i];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=113 */
static void call_113(const arg_t *v) { prog_113((int32_t)v[0].i); }
static const prog_desc_t desc_113 = {
    113, "pun_i8_u8_array", call_113,
    1, {PS("c", -6LL, 6LL)},
    2, {{"i", K_INT, 0}, {"x", K_UINT, 0}}
};

/* Sums the eight bytes of a 64-bit value with a walking pointer to unsigned 8-bit. */
/* PROG-BEGIN id=114 name=pun_bytes_of_long */
/* IN v -12 12 */
/* OBS s uint */
/* OBS x uint */
static void prog_114(int64_t v)
{
    int64_t w = v * 72340172838076673LL;
    uint8_t *p = (uint8_t *)&w;
    uint8_t *e = (uint8_t *)&w + 8;
    uint32_t s = 0U;
    uint32_t x = 0U;
    while (p < e) {
        x = *p;
        s += x;
        p++;
    }
    SNAP(1, x);
    SNAP(2, s);
    /* EPILOGUE */
    OBSERVE(0, s);
    OBSERVE(1, x);
}
/* PROG-END id=114 */
static void call_114(const arg_t *v) { prog_114((int64_t)v[0].i); }
static const prog_desc_t desc_114 = {
    114, "pun_bytes_of_long", call_114,
    1, {PS("v", -12LL, 12LL)},
    2, {{"s", K_UINT, 0}, {"x", K_UINT, 0}}
};

/* int to unsigned through the union, an unsigned increment (wrapping at -1), and back. */
/* TYPES-BEGIN id=115 */
union p115_w {
    int32_t i;
    uint32_t u;
};
/* TYPES-END id=115 */
/* PROG-BEGIN id=115 name=pun_member_roundtrip */
/* IN v -3 3 */
/* IN h 0 1 */
/* OBS t uint */
/* OBS x int */
static void prog_115(int32_t v, int32_t h)
{
    union p115_w w;
    uint32_t t = 0U;
    int32_t x = 0;
    w.i = v;
    if (h != 0) {
        w.i = 2147483647 - 3 + v;
    }
    t = w.u;
    w.u = t + 1U;
    x = w.i;
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, t);
    OBSERVE(1, x);
}
/* PROG-END id=115 */
static void call_115(const arg_t *v) { prog_115((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_115 = {
    115, "pun_member_roundtrip", call_115,
    2, {PS("v", -3LL, 3LL), PS("h", 0LL, 1LL)},
    2, {{"t", K_UINT, 0}, {"x", K_INT, 0}}
};

/* Union of a struct of two ints and an array of two ints (no padding): field writes, array reads. */
/* TYPES-BEGIN id=116 */
struct p116_pair {
    int32_t a;
    int32_t b;
};
union p116_w {
    struct p116_pair s;
    int32_t arr[2];
};
/* TYPES-END id=116 */
/* PROG-BEGIN id=116 name=pun_struct_array_view */
/* IN k 0 1 */
/* IN v -9 9 */
/* OBS x int */
/* OBS y int */
static void prog_116(int32_t k, int32_t v)
{
    union p116_w w;
    int32_t x = 0;
    int32_t y = 0;
    w.s.a = v;
    w.s.b = v * v;
    x = w.arr[k];
    SNAP(1, x);
    w.arr[1 - k] = 77;
    y = w.s.a + w.s.b;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, y);
}
/* PROG-END id=116 */
static void call_116(const arg_t *v) { prog_116((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_116 = {
    116, "pun_struct_array_view", call_116,
    2, {PS("k", 0LL, 1LL), PS("v", -9LL, 9LL)},
    2, {{"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* ========================================================================
   Family part: partial overwrites (ids 117 to 134)
   ======================================================================== */

/* Identity fill, then the constant middle range [4, 8) is overwritten; every cell is read. */
/* PROG-BEGIN id=117 name=part_middle */
/* IN c 1 3 */
/* OBS i int */
/* OBS x int */
static void prog_117(int32_t c)
{
    int32_t a[12];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 12; i++) {
        a[i] = i;
    }
    for (i = 4; i < 8; i++) {
        a[i] = -c;
    }
    for (i = 0; i < 12; i++) {
        x = a[i];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=117 */
static void call_117(const arg_t *v) { prog_117((int32_t)v[0].i); }
static const prog_desc_t desc_117 = {
    117, "part_middle", call_117,
    1, {PS("c", 1LL, 3LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Only the first cell is overwritten after a fill. */
/* PROG-BEGIN id=118 name=part_first_cell */
/* IN k 0 7 */
/* IN v -2 2 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_118(int32_t k, int32_t v)
{
    int32_t a[8];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 8; i++) {
        a[i] = 6;
    }
    a[0] = v;
    x = a[k];
    SNAP(1, x);
    y = a[0] + a[1];
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=118 */
static void call_118(const arg_t *v) { prog_118((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_118 = {
    118, "part_first_cell", call_118,
    2, {PS("k", 0LL, 7LL), PS("v", -2LL, 2LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Only the last cell is overwritten after a fill. */
/* PROG-BEGIN id=119 name=part_last_cell */
/* IN k 0 8 */
/* IN v -2 2 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_119(int32_t k, int32_t v)
{
    int32_t a[9];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 9; i++) {
        a[i] = 3 + i;
    }
    a[8] = v * 100;
    x = a[k];
    SNAP(1, x);
    y = a[8] - a[7];
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=119 */
static void call_119(const arg_t *v) { prog_119((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_119 = {
    119, "part_last_cell", call_119,
    2, {PS("k", 0LL, 8LL), PS("v", -2LL, 2LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Overwrites the inclusive range [lo, hi]; the loop does not execute when lo > hi. */
/* PROG-BEGIN id=120 name=part_range_lo_hi */
/* IN lo 0 9 */
/* IN hi 0 9 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_120(int32_t lo, int32_t hi)
{
    int32_t a[10] = {0};
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t z = 0;
    for (i = lo; i <= hi; i++) {
        a[i] = 1;
    }
    x = a[lo];
    SNAP(1, x);
    y = a[hi];
    SNAP(2, y);
    z = a[5];
    SNAP(3, z);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, z);
}
/* PROG-END id=120 */
static void call_120(const arg_t *v) { prog_120((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_120 = {
    120, "part_range_lo_hi", call_120,
    2, {PS("lo", 0LL, 9LL), PS("hi", 0LL, 9LL)},
    4, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"z", K_INT, 0}}
};

/* Half-open range [lo, hi) overwritten by a descending loop; empty when hi <= lo. */
/* PROG-BEGIN id=121 name=part_range_backward */
/* IN lo 0 8 */
/* IN hi 0 8 */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
static void prog_121(int32_t lo, int32_t hi, int32_t k)
{
    int32_t a[8];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 8; i++) {
        a[i] = 2;
    }
    for (i = hi - 1; i >= lo; i--) {
        a[i] = 40 + i;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=121 */
static void call_121(const arg_t *v) { prog_121((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_121 = {
    121, "part_range_backward", call_121,
    3, {PS("lo", 0LL, 8LL), PS("hi", 0LL, 8LL), PS("k", 0LL, 7LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Write at index n - 1 after a fill. */
/* PROG-BEGIN id=122 name=part_n_minus_1 */
/* IN n 1 12 */
/* IN k 0 11 */
/* OBS i int */
/* OBS x int */
static void prog_122(int32_t n, int32_t k)
{
    int32_t a[12];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 12; i++) {
        a[i] = 0;
    }
    a[n - 1] = 9;
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=122 */
static void call_122(const arg_t *v) { prog_122((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_122 = {
    122, "part_n_minus_1", call_122,
    2, {PS("n", 1LL, 12LL), PS("k", 0LL, 11LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Write at index n / 2. */
/* PROG-BEGIN id=123 name=part_n_half */
/* IN n 0 19 */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_123(int32_t n, int32_t k)
{
    int32_t a[10];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 10; i++) {
        a[i] = -i;
    }
    a[n / 2] = n;
    x = a[k];
    SNAP(1, x);
    y = a[n / 2];
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=123 */
static void call_123(const arg_t *v) { prog_123((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_123 = {
    123, "part_n_half", call_123,
    2, {PS("n", 0LL, 19LL), PS("k", 0LL, 9LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Write at index (n * 3) % 10. */
/* PROG-BEGIN id=124 name=part_n_times3_mod */
/* IN n 0 15 */
/* IN k 0 9 */
/* OBS i int */
/* OBS x int */
static void prog_124(int32_t n, int32_t k)
{
    int32_t a[10];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 10; i++) {
        a[i] = 100 + i;
    }
    a[(n * 3) % 10] = n;
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=124 */
static void call_124(const arg_t *v) { prog_124((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_124 = {
    124, "part_n_times3_mod", call_124,
    2, {PS("n", 0LL, 15LL), PS("k", 0LL, 9LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Two single-cell writes at parameter indices; the second wins when they are equal. */
/* PROG-BEGIN id=125 name=part_two_points */
/* IN i 0 6 */
/* IN j 0 6 */
/* OBS n int */
/* OBS x int */
/* OBS y int */
static void prog_125(int32_t i, int32_t j)
{
    int32_t a[7];
    int32_t n = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (n = 0; n < 7; n++) {
        a[n] = 0;
    }
    a[i] = 1;
    a[j] = 2;
    x = a[i];
    SNAP(1, x);
    y = a[3];
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, n);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=125 */
static void call_125(const arg_t *v) { prog_125((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_125 = {
    125, "part_two_points", call_125,
    2, {PS("i", 0LL, 6LL), PS("j", 0LL, 6LL)},
    3, {{"n", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Two overlapping three-cell ranges written one after the other. */
/* PROG-BEGIN id=126 name=part_overlapping_ranges */
/* IN lo 0 7 */
/* IN k 0 11 */
/* OBS i int */
/* OBS x int */
static void prog_126(int32_t lo, int32_t k)
{
    int32_t a[12] = {0};
    int32_t i = 0;
    int32_t x = 0;
    for (i = lo; i < lo + 3; i++) {
        a[i] = 1;
    }
    for (i = lo + 2; i < lo + 5; i++) {
        a[i] = 2;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=126 */
static void call_126(const arg_t *v) { prog_126((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_126 = {
    126, "part_overlapping_ranges", call_126,
    2, {PS("lo", 0LL, 7LL), PS("k", 0LL, 11LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* One field of the elements of [lo, hi] is overwritten; the other field is untouched. */
/* TYPES-BEGIN id=127 */
struct p127_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=127 */
/* PROG-BEGIN id=127 name=part_struct_field_range */
/* IN lo 0 6 */
/* IN hi 0 6 */
/* IN k 2 4 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_127(int32_t lo, int32_t hi, int32_t k)
{
    struct p127_s s[7];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 7; i++) {
        s[i].f = 0;
        s[i].g = i;
    }
    for (i = lo; i <= hi; i++) {
        s[i].f = 5;
    }
    x = s[k].f;
    SNAP(1, x);
    y = s[k].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=127 */
static void call_127(const arg_t *v) { prog_127((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_127 = {
    127, "part_struct_field_range", call_127,
    3, {PS("lo", 0LL, 6LL), PS("hi", 0LL, 6LL), PS("k", 2LL, 4LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Stride-2 overwrite of a parameter range. */
/* PROG-BEGIN id=128 name=part_stride_range */
/* IN lo 0 9 */
/* IN hi 0 9 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_128(int32_t lo, int32_t hi)
{
    int32_t a[10];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 10; i++) {
        a[i] = 0;
    }
    for (i = lo; i <= hi; i += 2) {
        a[i] = i + 1;
    }
    x = a[lo];
    SNAP(1, x);
    if (lo < 9) {
        y = a[lo + 1];
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=128 */
static void call_128(const arg_t *v) { prog_128((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_128 = {
    128, "part_stride_range", call_128,
    2, {PS("lo", 0LL, 9LL), PS("hi", 0LL, 9LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Overwrites the suffix of length n, with a start index computed as 11 - n. */
/* PROG-BEGIN id=129 name=part_from_end */
/* IN n 0 11 */
/* IN k 0 10 */
/* OBS i int */
/* OBS x int */
static void prog_129(int32_t n, int32_t k)
{
    int32_t a[11];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 11; i++) {
        a[i] = 1;
    }
    for (i = 11 - n; i < 11; i++) {
        a[i] = n + 1;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=129 */
static void call_129(const arg_t *v) { prog_129((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_129 = {
    129, "part_from_end", call_129,
    2, {PS("n", 0LL, 11LL), PS("k", 0LL, 10LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Shrinking ranges [r, 10 - r) written with r + 1 for r below n (nested loops). */
/* PROG-BEGIN id=130 name=part_onion */
/* IN n 0 5 */
/* IN k 0 9 */
/* OBS r int */
/* OBS i int */
/* OBS x int */
static void prog_130(int32_t n, int32_t k)
{
    int32_t a[10] = {0};
    int32_t r = 0;
    int32_t i = 0;
    int32_t x = 0;
    for (r = 0; r < n; r++) {
        for (i = r; i < 10 - r; i++) {
            a[i] = r + 1;
        }
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, r);
    OBSERVE(1, i);
    OBSERVE(2, x);
}
/* PROG-END id=130 */
static void call_130(const arg_t *v) { prog_130((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_130 = {
    130, "part_onion", call_130,
    2, {PS("n", 0LL, 5LL), PS("k", 0LL, 9LL)},
    3, {{"r", K_INT, 0}, {"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* No initial fill: only [lo, hi] is written, and a[k] is read only inside that range. */
/* PROG-BEGIN id=131 name=part_uninit_range_guard */
/* IN lo 0 6 */
/* IN hi 0 6 */
/* IN k 0 6 */
/* OBS i int */
/* OBS x int */
static void prog_131(int32_t lo, int32_t hi, int32_t k)
{
    int32_t a[7];
    int32_t i = 0;
    int32_t x = -1;
    for (i = lo; i <= hi; i++) {
        a[i] = i * i + lo;
    }
    if (lo <= k && k <= hi) {
        x = a[k];
        SNAP(1, x);
    }
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=131 */
static void call_131(const arg_t *v) { prog_131((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_131 = {
    131, "part_uninit_range_guard", call_131,
    3, {PS("lo", 0LL, 6LL), PS("hi", 0LL, 6LL), PS("k", 0LL, 6LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Write at an unsigned index (n * 7 + 3) % 16 after a wrapping multiplication. */
/* PROG-BEGIN id=132 name=part_idx_expr_unsigned */
/* IN n 0 40 */
/* IN k 0 15 */
/* OBS i uint */
/* OBS x int */
static void prog_132(uint32_t n, uint32_t k)
{
    int32_t a[16];
    uint32_t i = 0U;
    int32_t x = 0;
    for (i = 0U; i < 16U; i++) {
        a[i] = 0;
    }
    i = (n * 613566757U * 7U + 3U) % 16U;
    a[i] = 1;
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=132 */
static void call_132(const arg_t *v) { prog_132((uint32_t)v[0].u, (uint32_t)v[1].u); }
static const prog_desc_t desc_132 = {
    132, "part_idx_expr_unsigned", call_132,
    2, {PU("n", 0ULL, 40ULL), PU("k", 0ULL, 15ULL)},
    2, {{"i", K_UINT, 0}, {"x", K_INT, 0}}
};

/* Three loops: [0, p) gets 1, [p, q) gets 2 (empty when q <= p), [q, 9) gets 3. */
/* PROG-BEGIN id=133 name=part_split_three */
/* IN p 0 9 */
/* IN q 0 9 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_133(int32_t p, int32_t q)
{
    int32_t a[9];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t z = 0;
    for (i = 0; i < p; i++) {
        a[i] = 1;
    }
    for (i = p; i < q; i++) {
        a[i] = 2;
    }
    for (i = q; i < 9; i++) {
        a[i] = 3;
    }
    x = a[0];
    SNAP(1, x);
    y = a[4];
    SNAP(2, y);
    z = a[8];
    SNAP(3, z);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
    OBSERVE(3, z);
}
/* PROG-END id=133 */
static void call_133(const arg_t *v) { prog_133((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_133 = {
    133, "part_split_three", call_133,
    2, {PS("p", 0LL, 9LL), PS("q", 0LL, 9LL)},
    4, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"z", K_INT, 0}}
};

/* One cell of a filled matrix is overwritten; that cell and two fixed cells are read. */
/* PROG-BEGIN id=134 name=part_2d_cell */
/* IN r 0 3 */
/* IN c 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
/* OBS y int */
/* OBS z int */
static void prog_134(int32_t r, int32_t c)
{
    int32_t m[4][5];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    int32_t y = 0;
    int32_t z = 0;
    for (i = 0; i < 4; i++) {
        for (j = 0; j < 5; j++) {
            m[i][j] = 1;
        }
    }
    m[r][c] = 50 + r * 5 + c;
    x = m[r][c];
    SNAP(1, x);
    y = m[1][2];
    SNAP(2, y);
    z = m[3][4];
    SNAP(3, z);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
    OBSERVE(3, y);
    OBSERVE(4, z);
}
/* PROG-END id=134 */
static void call_134(const arg_t *v) { prog_134((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_134 = {
    134, "part_2d_cell", call_134,
    2, {PS("r", 0LL, 3LL), PS("c", 0LL, 4LL)},
    5, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}, {"z", K_INT, 0}}
};

/* ========================================================================
   Family ptr: pointers into arrays (ids 135 to 153)
   ======================================================================== */

/* A pointer to one cell (&a[k]) is written through. */
/* PROG-BEGIN id=135 name=ptr_single_cell */
/* IN k 0 7 */
/* IN j 0 7 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_135(int32_t k, int32_t j)
{
    int32_t a[8];
    int32_t *p = &a[k];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 8; i++) {
        a[i] = i;
    }
    *p = 77;
    x = a[j];
    SNAP(1, x);
    y = *p + a[0];
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=135 */
static void call_135(const arg_t *v) { prog_135((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_135 = {
    135, "ptr_single_cell", call_135,
    2, {PS("k", 0LL, 7LL), PS("j", 0LL, 7LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Writes *p and p[1] for a pointer to a[k]. */
/* PROG-BEGIN id=136 name=ptr_p0_p1 */
/* IN k 0 6 */
/* IN j 0 7 */
/* OBS i int */
/* OBS x int */
static void prog_136(int32_t k, int32_t j)
{
    int32_t a[8];
    int32_t *p = &a[k];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 8; i++) {
        a[i] = 0;
    }
    *p = 1;
    p[1] = 2;
    x = a[j];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=136 */
static void call_136(const arg_t *v) { prog_136((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_136 = {
    136, "ptr_p0_p1", call_136,
    2, {PS("k", 0LL, 6LL), PS("j", 0LL, 7LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Write through *(p + j) with p pointing to a[k]; k + j stays in bounds. */
/* PROG-BEGIN id=137 name=ptr_plus_j */
/* IN k 0 5 */
/* IN j 0 4 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_137(int32_t k, int32_t j)
{
    int32_t a[10];
    int32_t *p = &a[k];
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 10; i++) {
        a[i] = 10 + i;
    }
    *(p + j) = 5;
    x = a[k + j];
    SNAP(1, x);
    y = a[k];
    SNAP(2, y);
    y = a[4];
    SNAP(3, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=137 */
static void call_137(const arg_t *v) { prog_137((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_137 = {
    137, "ptr_plus_j", call_137,
    2, {PS("k", 0LL, 5LL), PS("j", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Pointer walking fill: for (p = a; p < a + 10; p++). */
/* PROG-BEGIN id=138 name=ptr_walk_fill */
/* IN k 0 9 */
/* IN c 0 2 */
/* OBS v int */
/* OBS x int */
static void prog_138(int32_t k, int32_t c)
{
    int32_t a[10];
    int32_t *p = a;
    int32_t v = c;
    int32_t x = 0;
    for (p = a; p < a + 10; p++) {
        *p = v;
        v += 3;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, x);
}
/* PROG-END id=138 */
static void call_138(const arg_t *v) { prog_138((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_138 = {
    138, "ptr_walk_fill", call_138,
    2, {PS("k", 0LL, 9LL), PS("c", 0LL, 2LL)},
    2, {{"v", K_INT, 0}, {"x", K_INT, 0}}
};

/* Index fill, then a pointer walking read loop with a running sum. */
/* PROG-BEGIN id=139 name=ptr_walk_read */
/* IN c -3 3 */
/* OBS i int */
/* OBS s int */
/* OBS x int */
static void prog_139(int32_t c)
{
    int32_t a[11];
    int32_t *p = a;
    int32_t i = 0;
    int32_t s = 0;
    int32_t x = 0;
    for (i = 0; i < 11; i++) {
        a[i] = c * (i - 5);
    }
    for (p = a; p < a + 11; p++) {
        x = *p;
        SNAP(1, x);
        s += x;
    }
    SNAP(2, s);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, s);
    OBSERVE(2, x);
}
/* PROG-END id=139 */
static void call_139(const arg_t *v) { prog_139((int32_t)v[0].i); }
static const prog_desc_t desc_139 = {
    139, "ptr_walk_read", call_139,
    1, {PS("c", -3LL, 3LL)},
    3, {{"i", K_INT, 0}, {"s", K_INT, 0}, {"x", K_INT, 0}}
};

/* Backward pointer walk from one past the end; the pointer never goes below the array. */
/* PROG-BEGIN id=140 name=ptr_walk_back */
/* IN k 0 8 */
/* OBS v int */
/* OBS x int */
static void prog_140(int32_t k)
{
    int16_t a[9];
    int16_t *p = a + 9;
    int32_t v = 0;
    int32_t x = 0;
    while (p > a) {
        p--;
        *p = (int16_t)(v * v);
        v++;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, x);
}
/* PROG-END id=140 */
static void call_140(const arg_t *v) { prog_140((int32_t)v[0].i); }
static const prog_desc_t desc_140 = {
    140, "ptr_walk_back", call_140,
    1, {PS("k", 0LL, 8LL)},
    2, {{"v", K_INT, 0}, {"x", K_INT, 0}}
};

/* Two pointers moving towards each other, swapping the cells they point to. */
/* PROG-BEGIN id=141 name=ptr_two_pointers */
/* IN k 0 9 */
/* OBS i int */
/* OBS t int */
/* OBS x int */
static void prog_141(int32_t k)
{
    int32_t a[10];
    int32_t *p = a;
    int32_t *q = a + 9;
    int32_t i = 0;
    int32_t t = 0;
    int32_t x = 0;
    for (i = 0; i < 10; i++) {
        a[i] = i * 7;
    }
    while (p < q) {
        t = *p;
        *p = *q;
        *q = t;
        p++;
        q--;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, t);
    OBSERVE(2, x);
}
/* PROG-END id=141 */
static void call_141(const arg_t *v) { prog_141((int32_t)v[0].i); }
static const prog_desc_t desc_141 = {
    141, "ptr_two_pointers", call_141,
    1, {PS("k", 0LL, 9LL)},
    3, {{"i", K_INT, 0}, {"t", K_INT, 0}, {"x", K_INT, 0}}
};

/* Copy of a prefix of length n between two arrays through two walking pointers. */
/* PROG-BEGIN id=142 name=ptr_copy */
/* IN n 0 8 */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
static void prog_142(int32_t n, int32_t k)
{
    int32_t a[8];
    int32_t b[8];
    int32_t *p = a;
    int32_t *q = b;
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 8; i++) {
        a[i] = i + 1;
        b[i] = 0;
    }
    for (i = 0; i < n; i++) {
        *q = *p * 2;
        p++;
        q++;
    }
    x = b[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=142 */
static void call_142(const arg_t *v) { prog_142((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_142 = {
    142, "ptr_copy", call_142,
    2, {PS("n", 0LL, 8LL), PS("k", 0LL, 7LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Pointer walk with stride 2 over an even-sized zero-initialized array. */
/* PROG-BEGIN id=143 name=ptr_stride2 */
/* IN k 0 11 */
/* OBS x int */
/* OBS v int */
static void prog_143(int32_t k)
{
    int32_t a[12] = {0};
    int32_t *p = a;
    int32_t x = 0;
    int32_t v = 1;
    for (p = a; p < a + 12; p += 2) {
        *p = v;
        v = v * 2;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, x);
    OBSERVE(1, v);
}
/* PROG-END id=143 */
static void call_143(const arg_t *v) { prog_143((int32_t)v[0].i); }
static const prog_desc_t desc_143 = {
    143, "ptr_stride2", call_143,
    1, {PS("k", 0LL, 11LL)},
    2, {{"x", K_INT, 0}, {"v", K_INT, 0}}
};

/* Pointer walking over an array of structs, writing both fields with ->. */
/* TYPES-BEGIN id=144 */
struct p144_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=144 */
/* PROG-BEGIN id=144 name=ptr_struct_walk */
/* IN k 0 5 */
/* OBS v int */
/* OBS x int */
/* OBS y int */
static void prog_144(int32_t k)
{
    struct p144_s s[6];
    struct p144_s *p = s;
    int32_t v = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (p = s; p < s + 6; p++) {
        p->f = v;
        p->g = 10 - v;
        v++;
    }
    x = s[k].f;
    SNAP(1, x);
    y = s[k].g;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=144 */
static void call_144(const arg_t *v) { prog_144((int32_t)v[0].i); }
static const prog_desc_t desc_144 = {
    144, "ptr_struct_walk", call_144,
    1, {PS("k", 0LL, 5LL)},
    3, {{"v", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* A pointer to one field of one element (&s[k].g) is written through. */
/* TYPES-BEGIN id=145 */
struct p145_s {
    int32_t f;
    int32_t g;
};
/* TYPES-END id=145 */
/* PROG-BEGIN id=145 name=ptr_field_ptr */
/* IN k 0 5 */
/* IN j 0 5 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_145(int32_t k, int32_t j)
{
    struct p145_s s[6];
    int32_t *q = &s[k].g;
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 6; i++) {
        s[i].f = i;
        s[i].g = 0;
    }
    *q = 3 + k;
    x = s[j].g;
    SNAP(1, x);
    y = s[j].f;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=145 */
static void call_145(const arg_t *v) { prog_145((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_145 = {
    145, "ptr_field_ptr", call_145,
    2, {PS("k", 0LL, 5LL), PS("j", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* A pointer to the first cell of row r of a matrix, indexed along the row. */
/* PROG-BEGIN id=146 name=ptr_row */
/* IN r 0 2 */
/* IN q 0 2 */
/* IN c 0 4 */
/* OBS i int */
/* OBS j int */
/* OBS x int */
static void prog_146(int32_t r, int32_t q, int32_t c)
{
    int32_t m[3][5];
    int32_t *p = &m[r][0];
    int32_t i = 0;
    int32_t j = 0;
    int32_t x = 0;
    for (i = 0; i < 3; i++) {
        for (j = 0; j < 5; j++) {
            m[i][j] = 0;
        }
    }
    for (j = 0; j < 5; j++) {
        p[j] = 20 + j;
    }
    x = m[q][c];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, j);
    OBSERVE(2, x);
}
/* PROG-END id=146 */
static void call_146(const arg_t *v) { prog_146((int32_t)v[0].i, (int32_t)v[1].i, (int32_t)v[2].i); }
static const prog_desc_t desc_146 = {
    146, "ptr_row", call_146,
    3, {PS("r", 0LL, 2LL), PS("q", 0LL, 2LL), PS("c", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"j", K_INT, 0}, {"x", K_INT, 0}}
};

/* Negative offsets from a pointer to a[k], k >= 2: *(p - 1) and p[-2]. */
/* PROG-BEGIN id=147 name=ptr_minus */
/* IN k 2 8 */
/* IN j 0 8 */
/* OBS i int */
/* OBS x int */
static void prog_147(int32_t k, int32_t j)
{
    int32_t a[9];
    int32_t *p = &a[k];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 9; i++) {
        a[i] = 0;
    }
    *(p - 1) = 1;
    p[-2] = 2;
    x = a[j];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=147 */
static void call_147(const arg_t *v) { prog_147((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_147 = {
    147, "ptr_minus", call_147,
    2, {PS("k", 2LL, 8LL), PS("j", 0LL, 8LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Pointer walk bounded by a + n; reads the last written cell. */
/* PROG-BEGIN id=148 name=ptr_walk_param_bound */
/* IN n 0 12 */
/* OBS v int */
/* OBS x int */
/* OBS y int */
static void prog_148(int32_t n)
{
    int32_t a[12];
    int32_t *p = a;
    int32_t v = 0;
    int32_t x = -1;
    int32_t y = -1;
    for (p = a; p < a + n; p++) {
        *p = 100 - v;
        v++;
    }
    if (n > 0) {
        x = a[n - 1];
        SNAP(1, x);
        y = *(p - 1);
        SNAP(2, y);
    }
    /* EPILOGUE */
    OBSERVE(0, v);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=148 */
static void call_148(const arg_t *v) { prog_148((int32_t)v[0].i); }
static const prog_desc_t desc_148 = {
    148, "ptr_walk_param_bound", call_148,
    1, {PS("n", 0LL, 12LL)},
    3, {{"v", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Two pointers into the same array that alias when the parameters are equal. */
/* PROG-BEGIN id=149 name=ptr_alias_two */
/* IN i 0 5 */
/* IN j 0 5 */
/* OBS n int */
/* OBS x int */
/* OBS y int */
static void prog_149(int32_t i, int32_t j)
{
    int32_t a[6];
    int32_t *p = &a[i];
    int32_t *q = &a[j];
    int32_t n = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (n = 0; n < 6; n++) {
        a[n] = -1;
    }
    *p = 1;
    *q = 2;
    x = *p;
    SNAP(1, x);
    y = a[i] + a[j];
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, n);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=149 */
static void call_149(const arg_t *v) { prog_149((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_149 = {
    149, "ptr_alias_two", call_149,
    2, {PS("i", 0LL, 5LL), PS("j", 0LL, 5LL)},
    3, {{"n", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* A pointer to a scalar local or to an array cell, chosen by a branch. */
/* PROG-BEGIN id=150 name=ptr_scalar_or_cell */
/* IN c 0 1 */
/* IN k 0 4 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_150(int32_t c, int32_t k)
{
    int32_t a[5];
    int32_t y = 4;
    int32_t *p = &y;
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 5; i++) {
        a[i] = i;
    }
    if (c != 0) {
        p = &a[2];
    }
    *p = 9;
    x = a[k];
    SNAP(1, x);
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=150 */
static void call_150(const arg_t *v) { prog_150((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_150 = {
    150, "ptr_scalar_or_cell", call_150,
    2, {PS("c", 0LL, 1LL), PS("k", 0LL, 4LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Index loop through a pointer to the middle of the array: p = a + 2, p[i]. */
/* PROG-BEGIN id=151 name=ptr_offset_base */
/* IN n 0 6 */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
static void prog_151(int32_t n, int32_t k)
{
    int32_t a[8] = {0};
    int32_t *p = a + 2;
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < n; i++) {
        p[i] = i + 1;
    }
    x = a[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=151 */
static void call_151(const arg_t *v) { prog_151((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_151 = {
    151, "ptr_offset_base", call_151,
    2, {PS("n", 0LL, 6LL), PS("k", 0LL, 7LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Byte view of an array of 16-bit cells through a pointer to unsigned 8-bit (little endian). */
/* PROG-BEGIN id=152 name=ptr_byte_view */
/* IN k 0 7 */
/* OBS i int */
/* OBS x uint */
static void prog_152(int32_t k)
{
    int16_t a[4];
    uint8_t *b = (uint8_t *)a;
    int32_t i = 0;
    uint32_t x = 0U;
    for (i = 0; i < 4; i++) {
        a[i] = (int16_t)(i * 4660 - 300);
    }
    x = b[k];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=152 */
static void call_152(const arg_t *v) { prog_152((int32_t)v[0].i); }
static const prog_desc_t desc_152 = {
    152, "ptr_byte_view", call_152,
    1, {PS("k", 0LL, 7LL)},
    2, {{"i", K_INT, 0}, {"x", K_UINT, 0}}
};

/* A pointer to the array member of a struct, written through and read back by field. */
/* TYPES-BEGIN id=153 */
struct p153_t {
    int32_t n;
    int32_t a[6];
};
/* TYPES-END id=153 */
/* PROG-BEGIN id=153 name=ptr_member_array */
/* IN k 0 5 */
/* IN j 0 5 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_153(int32_t k, int32_t j)
{
    struct p153_t t;
    int32_t *p = t.a;
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    t.n = 6;
    for (i = 0; i < t.n; i++) {
        p[i] = i * i;
    }
    p[k] = -1;
    x = t.a[j];
    SNAP(1, x);
    y = t.n;
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=153 */
static void call_153(const arg_t *v) { prog_153((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_153 = {
    153, "ptr_member_array", call_153,
    2, {PS("k", 0LL, 5LL), PS("j", 0LL, 5LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Glue target 154: struct copy followed by bound-variable mutation (copy_loses_referers pattern). */
/* TYPES-BEGIN id=154 */
struct p154_t {
    int32_t a[8];
};
/* TYPES-END id=154 */
/* PROG-BEGIN id=154 name=glue_copy_mutate */
/* IN k 0 7 */
/* IN j 0 7 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_154(int32_t k, int32_t j)
{
    struct p154_t s;
    struct p154_t t;
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 8; i++) {
        s.a[i] = 0;
    }
    i = k;
    s.a[i] = 7;
    t = s;
    i = j;
    x = t.a[k];
    SNAP(1, x);
    y = t.a[j];
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=154 */
static void call_154(const arg_t *v) { prog_154((int32_t)v[0].i, (int32_t)v[1].i); }
static const prog_desc_t desc_154 = {
    154, "glue_copy_mutate", call_154,
    2, {PS("k", 0LL, 7LL), PS("j", 0LL, 7LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Glue target 155: chained struct copies followed by bound-variable increment. */
/* TYPES-BEGIN id=155 */
struct p155_t {
    int32_t a[8];
};
/* TYPES-END id=155 */
/* PROG-BEGIN id=155 name=glue_copy_chain */
/* IN k 0 6 */
/* OBS i int */
/* OBS x int */
/* OBS y int */
static void prog_155(int32_t k)
{
    struct p155_t s;
    struct p155_t t;
    struct p155_t u;
    int32_t i = 0;
    int32_t x = 0;
    int32_t y = 0;
    for (i = 0; i < 8; i++) {
        s.a[i] = i;
    }
    i = k;
    s.a[i] = 99;
    t = s;
    u = t;
    i = i + 1;
    x = u.a[k];
    SNAP(1, x);
    y = u.a[i];
    SNAP(2, y);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
    OBSERVE(2, y);
}
/* PROG-END id=155 */
static void call_155(const arg_t *v) { prog_155((int32_t)v[0].i); }
static const prog_desc_t desc_155 = {
    155, "glue_copy_chain", call_155,
    1, {PS("k", 0LL, 6LL)},
    3, {{"i", K_INT, 0}, {"x", K_INT, 0}, {"y", K_INT, 0}}
};

/* Glue target 156: byte pointer indexing across inner array boundary (pointer_index_range pattern). */
/* PROG-BEGIN id=156 name=glue_ptr_inner_arr */
/* IN k 0 7 */
/* OBS i int */
/* OBS x int */
static void prog_156(int32_t k)
{
    uint8_t m[2][4];
    uint8_t *p = (uint8_t *)&m;
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 8; i++) {
        p[i] = (uint8_t)i;
    }
    p[k] = 42U;
    x = (int32_t)m[k / 4][k % 4];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=156 */
static void call_156(const arg_t *v) { prog_156((int32_t)v[0].i); }
static const prog_desc_t desc_156 = {
    156, "glue_ptr_inner_arr", call_156,
    1, {PS("k", 0LL, 7LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
};

/* Glue target 157: safe non-wrapping unsigned index arithmetic + readback. */
/* PROG-BEGIN id=157 name=glue_unsigned_safe */
/* IN k 0 6 */
/* OBS i uint */
/* OBS x int */
static void prog_157(uint32_t k)
{
    int32_t a[8];
    uint32_t i = 0U;
    int32_t x = 0;
    for (i = 0U; i < 8U; i++) {
        a[i] = (int32_t)(i * 3U);
    }
    i = k;
    a[i + 1U] = 77;
    i = i + 1U;
    x = a[i];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=157 */
static void call_157(const arg_t *v) { prog_157((uint32_t)v[0].u); }
static const prog_desc_t desc_157 = {
    157, "glue_unsigned_safe", call_157,
    1, {PU("k", 0ULL, 6ULL)},
    2, {{"i", K_UINT, 0}, {"x", K_INT, 0}}
};

/* Glue target 158: nested block scope with symbolic bound mutation. */
/* PROG-BEGIN id=158 name=glue_nested_scope */
/* IN k 1 6 */
/* OBS i int */
/* OBS x int */
static void prog_158(int32_t k)
{
    int32_t a[8];
    int32_t i = 0;
    int32_t x = 0;
    for (i = 0; i < 8; i++) {
        a[i] = 10 + i;
    }
    {
        int32_t j = k;
        a[j] = 55;
        j = j - 1;
        a[j] = 66;
    }
    x = a[k] + a[k - 1];
    SNAP(1, x);
    /* EPILOGUE */
    OBSERVE(0, i);
    OBSERVE(1, x);
}
/* PROG-END id=158 */
static void call_158(const arg_t *v) { prog_158((int32_t)v[0].i); }
static const prog_desc_t desc_158 = {
    158, "glue_nested_scope", call_158,
    1, {PS("k", 1LL, 6LL)},
    2, {{"i", K_INT, 0}, {"x", K_INT, 0}}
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
    &desc_141, &desc_142, &desc_143, &desc_144, &desc_145, &desc_146, &desc_147,
    &desc_148, &desc_149, &desc_150, &desc_151, &desc_152, &desc_153,
    &desc_154, &desc_155, &desc_156, &desc_157, &desc_158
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
