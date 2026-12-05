/* Real C99 multi-object ground-truth oracle for Model_core verification.

   Purpose
   -------
   Executes concrete, strictly UB-free C99 memory operations over several
   objects at once (globals, locals, heap blocks) and prints a deterministic
   trace of every effect and every observed result. A differential probe
   replays each trace on the verified Model_core (one base per C object,
   singleton abstract values) and on Frama-C's Cvalue.Model, and checks that
   every concrete result below is contained in the abstract result.

   Build contract: gcc and clang, -std=c99 -O2 / -O0 -Wall -Wextra -Werror;
   the four binaries print byte-identical output. No arguments, no input, no
   environment dependence, no pointer values printed. Only <stddef.h>,
   <stdint.h>, <stdio.h>, <stdlib.h>, <string.h>.

   Trace format (one item per line, single spaces, decimal integers)
   -----------------------------------------------------------------
     S <scenario_id> <tag>                      begin scenario
     B <base> <size_bytes> <G|L|H>              object declared; bases 1..N per scenario
     W <base> <byte_off> <nbytes> <value>       bytes [off, off+nbytes) now hold value (LE)
     C <dbase> <doff> <sbase> <soff> <nbytes>   memcpy (non-overlapping)
     M <dbase> <doff> <sbase> <soff> <nbytes>   memmove (overlap allowed)
     R <base> <byte_off> <nbytes> <value|U>     load as unsigned LE integer, U if any
                                                byte is uninitialized
     P <ba> <oa> <la> <bb> <ob> <lb> <0|1|2>    overlap of byte ranges: 0 disjoint,
                                                1 overlapping not identical, 2 identical
     F <base>                                   free (heap object becomes dead)
     E                                          end scenario
   nbytes of W and R is 1, 2, 4 or 8. Every value is assembled byte by byte
   from the object representation, read through unsigned char, as a
   little-endian unsigned integer, so the trace never depends on host
   endianness (typed stores are re-read through unsigned char to produce W).

   Format decisions
   ----------------
   - Globals: every global object is reset to all-zero bytes when it is
     declared (modelling C static zero-initialization of a fresh program) and
     the trace states this with explicit W lines of value 0 right after its
     B line, covering the whole object greedily with 8/4/2/1-byte chunks.
     Local and heap objects are fresh (all bytes uninitialized) at B.
   - Heap objects still live at the end of a scenario are freed, with an F
     line each, just before E. Local and global objects die silently at E.
   - realloc(old, n) is traced as: B <new> n H, then C <new> 0 <old> 0
     min(old_size, n), then F <old>. The new block always gets a new base id.
   - Struct padding bytes are never written by this program (no byte-level
     store ever targets a struct object), so they stay uninitialized in the
     shadow map and every read touching them prints U. A whole-struct
     assignment (dst = src) is traced as C <dst> 0 <src> 0 sizeof: members
     are copied exactly and padding remains uninitialized on both sides, which
     is exactly what the C rule (padding takes unspecified values) allows to
     be observed by this program, since it never reads such bytes.
   - The same memcpy may carry uninitialized source bytes; the destination
     bytes then become uninitialized (the shadow map is copied along).

   UB-avoidance argument
   ---------------------
   - Indeterminate values: each object has a shadow byte map of initialized
     bytes. A value is only read through a typed lvalue when every byte of it
     is initialized; R lines are produced through unsigned char reads, and
     only when every byte is initialized (otherwise U is printed without
     reading). memcpy/memmove of possibly indeterminate bytes is done through
     the library functions, which access bytes as unsigned char (no trap
     representation).
   - Bounds and lifetime: every access is checked against the object size and
     liveness in get_obj(); a failed check aborts with exit status 2 and a
     message on stderr (it never happens; it guards the generator itself).
     Freed objects are never accessed and their pointers are never used again
     (not even compared); the pointer field is cleared on free.
   - Pointer comparisons: relational operators are only applied to pointers
     into the same object (including one past its end); across objects only
     == is used, between live objects.
   - Alignment: typed accesses only use element / member lvalues of objects
     of that declared type (or heap blocks used only through one element
     type); all unaligned or cross-element accesses go through memcpy or
     unsigned char.
   - Strict aliasing: declared-type objects (local / global arrays, scalars,
     structs) may be modified through unsigned char or memcpy and read through
     their declared type. Heap blocks are either untyped byte buffers (only
     memcpy / unsigned char access), typed element arrays (only typed element
     stores and loads of their single element type, plus unsigned char reads)
     or structs (only member stores, member loads, whole-struct memcpy from an
     object of the same struct type, plus unsigned char reads).
   - Arithmetic: all value arithmetic is on uint64_t (no signed overflow);
     shifts are always smaller than 64. */

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_OBJS 24
#define MAX_OBJ_SIZE 128
#define SCEN_PER_TAG 200

/* ------------------------------------------------------------------------
   Deterministic PRNG (xorshift64)
   ------------------------------------------------------------------------ */

static uint64_t rng_state = UINT64_C(0x9e3779b97f4a7c15);

static uint64_t rnd64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

/* Uniform-ish in [0, n), n > 0. */
static size_t rnd_below(size_t n) {
    return (size_t)(rnd64() % (uint64_t)n);
}

/* Random value fitting in n bytes, biased towards boundary values. */
static uint64_t rnd_value(size_t n) {
    uint64_t v;
    switch (rnd_below(8)) {
        case 0: v = 0u; break;
        case 1: v = ~UINT64_C(0); break;
        case 2: v = (uint64_t)rnd_below(256); break;
        case 3: v = UINT64_C(1) << (rnd_below(64)); break;
        default: v = rnd64(); break;
    }
    if (n < 8u) {
        v &= (UINT64_C(1) << (8u * n)) - 1u;
    }
    return v;
}

/* Random access width in {1,2,4,8}, at most maxw (maxw >= 1). */
static size_t rnd_width(size_t maxw) {
    static const size_t widths[4] = {1u, 2u, 4u, 8u};
    size_t w;
    do {
        w = widths[rnd_below(4u)];
    } while (w > maxw);
    return w;
}

/* Random offset for an n-byte access in an object of size bytes:
   half of the time aligned on n (relative to the object start). */
static size_t rnd_off(size_t size, size_t n) {
    if (rnd_below(2u) == 0u) {
        return rnd_below((size - n) / n + 1u) * n;
    }
    return rnd_below(size - n + 1u);
}

/* ------------------------------------------------------------------------
   Object registry with shadow initialization maps
   ------------------------------------------------------------------------ */

typedef struct {
    unsigned char *p;     /* start of the object (NULL once dead) */
    size_t size;          /* size in bytes */
    char kind;            /* 'G', 'L' or 'H' */
    int live;
    unsigned char init[MAX_OBJ_SIZE];
} obj_t;

static obj_t objs[MAX_OBJS + 1];
static int nobjs;
static unsigned long scen_counter;

static void fail(const char *what) {
    fprintf(stderr, "c99_model_oracle: internal check failed: %s\n", what);
    exit(2);
}

static obj_t *get_obj(int id, size_t off, size_t n) {
    obj_t *o;
    if (id < 1 || id > nobjs) {
        fail("bad base id");
    }
    o = &objs[id];
    if (!o->live || o->p == NULL) {
        fail("access to dead object");
    }
    if (off > o->size || n > o->size - off) {
        fail("out of bounds");
    }
    return o;
}

static size_t obj_size(int id) {
    return get_obj(id, 0u, 0u)->size;
}

static int all_init(int id, size_t off, size_t n) {
    obj_t *o = get_obj(id, off, n);
    size_t i;
    for (i = 0; i < n; i++) {
        if (!o->init[off + i]) {
            return 0;
        }
    }
    return 1;
}

static uint64_t le_value(const obj_t *o, size_t off, size_t n) {
    uint64_t v = 0u;
    size_t i;
    for (i = 0; i < n; i++) {
        v |= (uint64_t)o->p[off + i] << (8u * i);
    }
    return v;
}

static void check_width(size_t n) {
    if (n != 1u && n != 2u && n != 4u && n != 8u) {
        fail("bad access width");
    }
}

/* Print a W line for bytes that were just stored (all initialized). */
static void emit_w(int id, size_t off, size_t n) {
    obj_t *o = get_obj(id, off, n);
    check_width(n);
    if (!all_init(id, off, n)) {
        fail("W over uninitialized bytes");
    }
    printf("W %d %lu %lu %llu\n", id, (unsigned long)off, (unsigned long)n,
           (unsigned long long)le_value(o, off, n));
}

/* Record that a typed store just wrote bytes [off, off+n) of object id. */
static void mark_store(int id, size_t off, size_t n) {
    obj_t *o = get_obj(id, off, n);
    memset(o->init + off, 1, n);
    emit_w(id, off, n);
}

static void begin_scenario(const char *tag) {
    nobjs = 0;
    scen_counter++;
    printf("S %lu %s\n", scen_counter, tag);
}

static int decl(void *p, size_t size, char kind) {
    obj_t *o;
    int id;
    if (nobjs >= MAX_OBJS || p == NULL || size == 0u || size > MAX_OBJ_SIZE) {
        fail("decl");
    }
    id = ++nobjs;
    o = &objs[id];
    o->p = (unsigned char *)p;
    o->size = size;
    o->kind = kind;
    o->live = 1;
    memset(o->init, 0, sizeof o->init);
    printf("B %d %lu %c\n", id, (unsigned long)size, kind);
    if (kind == 'G') {
        size_t off = 0u;
        memset(p, 0, size);
        memset(o->init, 1, size);
        while (off < size) {
            size_t n = 8u;
            while (n > size - off) {
                n /= 2u;
            }
            emit_w(id, off, n);
            off += n;
        }
    }
    return id;
}

static int heap_new(size_t size) {
    void *p = malloc(size);
    if (p == NULL) {
        fail("malloc");
    }
    return decl(p, size, 'H');
}

static void op_free(int id) {
    obj_t *o = get_obj(id, 0u, 0u);
    if (o->kind != 'H') {
        fail("free of non-heap object");
    }
    free(o->p);
    o->p = NULL;
    o->live = 0;
    printf("F %d\n", id);
}

static void end_scenario(void) {
    int id;
    for (id = 1; id <= nobjs; id++) {
        if (objs[id].live && objs[id].kind == 'H') {
            op_free(id);
        }
    }
    for (id = 1; id <= nobjs; id++) {
        objs[id].live = 0;
        objs[id].p = NULL;
    }
    printf("E\n");
}

/* Store the LE encoding of v (n bytes) at [off, off+n) through memcpy. */
static void store_bytes(int id, size_t off, size_t n, uint64_t v) {
    obj_t *o = get_obj(id, off, n);
    unsigned char tmp[8];
    size_t i;
    check_width(n);
    for (i = 0; i < n; i++) {
        tmp[i] = (unsigned char)((v >> (8u * i)) & 0xffu);
    }
    memcpy(o->p + off, tmp, n);
    memset(o->init + off, 1, n);
    if (le_value(o, off, n) != v) {
        fail("store_bytes readback");
    }
    emit_w(id, off, n);
}

static void load(int id, size_t off, size_t n) {
    obj_t *o = get_obj(id, off, n);
    check_width(n);
    if (!all_init(id, off, n)) {
        printf("R %d %lu %lu U\n", id, (unsigned long)off, (unsigned long)n);
    } else {
        printf("R %d %lu %lu %llu\n", id, (unsigned long)off, (unsigned long)n,
               (unsigned long long)le_value(o, off, n));
    }
}

/* A typed load produced the value whose representation is at val; it must
   match the object bytes (endianness-independent consistency check). */
static void check_typed(int id, size_t off, const void *val, size_t n) {
    obj_t *o = get_obj(id, off, n);
    if (!all_init(id, off, n)) {
        fail("typed load of uninitialized bytes");
    }
    if (memcmp(o->p + off, val, n) != 0) {
        fail("typed load mismatch");
    }
}

/* Shadow update and trace line for a copy already performed (or performed
   by a struct assignment / realloc). */
static void record_copy(char op, int d, size_t doff, int s, size_t soff, size_t n) {
    obj_t *od = get_obj(d, doff, n);
    obj_t *os = get_obj(s, soff, n);
    memmove(od->init + doff, os->init + soff, n);
    printf("%c %d %lu %d %lu %lu\n", op, d, (unsigned long)doff, s,
           (unsigned long)soff, (unsigned long)n);
}

static void op_copy(int d, size_t doff, int s, size_t soff, size_t n) {
    obj_t *od = get_obj(d, doff, n);
    obj_t *os = get_obj(s, soff, n);
    if (n == 0u) {
        fail("empty copy");
    }
    if (d == s && doff < soff + n && soff < doff + n) {
        fail("overlapping memcpy");
    }
    memcpy(od->p + doff, os->p + soff, n);
    record_copy('C', d, doff, s, soff, n);
}

static void op_move(int d, size_t doff, int s, size_t soff, size_t n) {
    obj_t *od = get_obj(d, doff, n);
    obj_t *os = get_obj(s, soff, n);
    if (n == 0u) {
        fail("empty move");
    }
    memmove(od->p + doff, os->p + soff, n);
    record_copy('M', d, doff, s, soff, n);
}

/* Overlap of [oa, oa+la) in a and [ob, ob+lb) in b, computed with
   unsigned char pointer arithmetic inside one object, and base identity
   (==) across objects. */
static int op_overlap(int a, size_t oa, size_t la, int b, size_t ob, size_t lb) {
    obj_t *A = get_obj(a, oa, la);
    obj_t *Bo = get_obj(b, ob, lb);
    int r;
    if (la == 0u || lb == 0u) {
        fail("empty range");
    }
    if (a != b) {
        if (A->p == Bo->p) {
            fail("distinct live objects share an address");
        }
        r = 0;
    } else {
        const unsigned char *pa = A->p + oa;
        const unsigned char *pb = A->p + ob;
        if (pa == pb && la == lb) {
            r = 2;
        } else if (pa < pb + lb && pb < pa + la) {
            r = 1;
        } else {
            r = 0;
        }
    }
    printf("P %d %lu %lu %d %lu %lu %d\n", a, (unsigned long)oa, (unsigned long)la,
           b, (unsigned long)ob, (unsigned long)lb, r);
    return r;
}

static void rand_store(int id) {
    size_t size = obj_size(id);
    size_t n = rnd_width(size);
    size_t off = rnd_off(size, n);
    store_bytes(id, off, n, rnd_value(n));
}

static void rand_load(int id) {
    size_t size = obj_size(id);
    size_t n = rnd_width(size);
    size_t off = rnd_off(size, n);
    load(id, off, n);
}

/* Read the whole object back in greedy 8/4/2/1 chunks. */
static void scan_obj(int id) {
    size_t size = obj_size(id);
    size_t off = 0u;
    while (off < size) {
        size_t n = 8u;
        while (n > size - off) {
            n /= 2u;
        }
        load(id, off, n);
        off += n;
    }
}

/* Declare a byte buffer of a random kind: the given global, the given
   local, or a fresh heap block of random size in [lo, hi]. */
static int new_buffer(int allow_global, unsigned char *loc, size_t lsize,
                      unsigned char *glob, size_t gsize, size_t lo, size_t hi) {
    size_t k = rnd_below(allow_global ? 3u : 2u);
    if (k == 0u) {
        return decl(loc, lsize, 'L');
    }
    if (k == 1u) {
        return heap_new(lo + rnd_below(hi - lo + 1u));
    }
    return decl(glob, gsize, 'G');
}

/* ------------------------------------------------------------------------
   Global objects (reset to zero at each declaration)
   ------------------------------------------------------------------------ */

static unsigned char g_buf0[64];
static unsigned char g_buf1[48];
static unsigned char g_buf2[40];
static uint8_t g_u8[32];
static uint16_t g_u16[16];
static uint32_t g_u32[8];
static uint64_t g_u64[4];

/* ------------------------------------------------------------------------
   scalar_rw
   ------------------------------------------------------------------------ */

static void sc_scalar_rw(void) {
    unsigned char la[40];
    uint8_t v8;
    uint16_t v16;
    uint32_t v32;
    uint64_t v64;
    int buf, ids[4], step, k;

    begin_scenario("scalar_rw");
    buf = new_buffer(1, la, sizeof la, g_buf0, sizeof g_buf0, 8u, 64u);
    ids[0] = decl(&v8, sizeof v8, 'L');
    ids[1] = decl(&v16, sizeof v16, 'L');
    ids[2] = decl(&v32, sizeof v32, 'L');
    ids[3] = decl(&v64, sizeof v64, 'L');
    for (step = 0; step < 16; step++) {
        switch (rnd_below(6u)) {
            case 0:
            case 1:
                rand_store(buf);
                break;
            case 2:
            case 3:
                rand_load(buf);
                break;
            case 4:
                k = (int)rnd_below(4u);
                switch (k) {
                    case 0: v8 = (uint8_t)rnd_value(1u); mark_store(ids[0], 0u, 1u); break;
                    case 1: v16 = (uint16_t)rnd_value(2u); mark_store(ids[1], 0u, 2u); break;
                    case 2: v32 = (uint32_t)rnd_value(4u); mark_store(ids[2], 0u, 4u); break;
                    default: v64 = rnd_value(8u); mark_store(ids[3], 0u, 8u); break;
                }
                break;
            default:
                k = (int)rnd_below(4u);
                if (rnd_below(2u) == 0u) {
                    rand_store(ids[k]);
                } else {
                    rand_load(ids[k]);
                }
                break;
        }
    }
    /* Typed loads of the scalars that are fully initialized. */
    if (all_init(ids[0], 0u, 1u)) { uint8_t x = v8; check_typed(ids[0], 0u, &x, 1u); }
    if (all_init(ids[1], 0u, 2u)) { uint16_t x = v16; check_typed(ids[1], 0u, &x, 2u); }
    if (all_init(ids[2], 0u, 4u)) { uint32_t x = v32; check_typed(ids[2], 0u, &x, 4u); }
    if (all_init(ids[3], 0u, 8u)) { uint64_t x = v64; check_typed(ids[3], 0u, &x, 8u); }
    load(ids[0], 0u, 1u);
    load(ids[1], 0u, 2u);
    load(ids[2], 0u, 4u);
    load(ids[3], 0u, 8u);
    for (step = 0; step < 4; step++) {
        rand_load(buf);
    }
    end_scenario();
}

/* ------------------------------------------------------------------------
   struct_rw
   ------------------------------------------------------------------------ */

struct S1 {
    uint8_t a;
    uint32_t b;
    uint16_t c;
    uint64_t d;
    uint8_t e;
};

struct S2 {
    uint16_t h[3];
    uint32_t w;
    uint8_t t[5];
    uint64_t q;
};

static void s1_store(struct S1 *s, int id) {
    switch (rnd_below(5u)) {
        case 0: s->a = (uint8_t)rnd_value(1u);
            mark_store(id, offsetof(struct S1, a), sizeof s->a); break;
        case 1: s->b = (uint32_t)rnd_value(4u);
            mark_store(id, offsetof(struct S1, b), sizeof s->b); break;
        case 2: s->c = (uint16_t)rnd_value(2u);
            mark_store(id, offsetof(struct S1, c), sizeof s->c); break;
        case 3: s->d = rnd_value(8u);
            mark_store(id, offsetof(struct S1, d), sizeof s->d); break;
        default: s->e = (uint8_t)rnd_value(1u);
            mark_store(id, offsetof(struct S1, e), sizeof s->e); break;
    }
}

static void s1_load_members(const struct S1 *s, int id) {
    size_t off;
    off = offsetof(struct S1, a);
    if (all_init(id, off, 1u)) { uint8_t x = s->a; check_typed(id, off, &x, 1u); }
    load(id, off, 1u);
    off = offsetof(struct S1, b);
    if (all_init(id, off, 4u)) { uint32_t x = s->b; check_typed(id, off, &x, 4u); }
    load(id, off, 4u);
    off = offsetof(struct S1, c);
    if (all_init(id, off, 2u)) { uint16_t x = s->c; check_typed(id, off, &x, 2u); }
    load(id, off, 2u);
    off = offsetof(struct S1, d);
    if (all_init(id, off, 8u)) { uint64_t x = s->d; check_typed(id, off, &x, 8u); }
    load(id, off, 8u);
    off = offsetof(struct S1, e);
    if (all_init(id, off, 1u)) { uint8_t x = s->e; check_typed(id, off, &x, 1u); }
    load(id, off, 1u);
}

static int s1_members_init(int id) {
    return all_init(id, offsetof(struct S1, a), 1u)
        && all_init(id, offsetof(struct S1, b), 4u)
        && all_init(id, offsetof(struct S1, c), 2u)
        && all_init(id, offsetof(struct S1, d), 8u)
        && all_init(id, offsetof(struct S1, e), 1u);
}

static void s2_store(struct S2 *s, int id) {
    size_t i;
    switch (rnd_below(4u)) {
        case 0:
            i = rnd_below(3u);
            s->h[i] = (uint16_t)rnd_value(2u);
            mark_store(id, offsetof(struct S2, h) + i * sizeof s->h[0], sizeof s->h[0]);
            break;
        case 1:
            s->w = (uint32_t)rnd_value(4u);
            mark_store(id, offsetof(struct S2, w), sizeof s->w);
            break;
        case 2:
            i = rnd_below(5u);
            s->t[i] = (uint8_t)rnd_value(1u);
            mark_store(id, offsetof(struct S2, t) + i, 1u);
            break;
        default:
            s->q = rnd_value(8u);
            mark_store(id, offsetof(struct S2, q), sizeof s->q);
            break;
    }
}

static void s2_load_members(const struct S2 *s, int id) {
    size_t i, off;
    for (i = 0; i < 3u; i++) {
        off = offsetof(struct S2, h) + i * sizeof s->h[0];
        if (all_init(id, off, 2u)) { uint16_t x = s->h[i]; check_typed(id, off, &x, 2u); }
        load(id, off, 2u);
    }
    off = offsetof(struct S2, w);
    if (all_init(id, off, 4u)) { uint32_t x = s->w; check_typed(id, off, &x, 4u); }
    load(id, off, 4u);
    for (i = 0; i < 5u; i++) {
        off = offsetof(struct S2, t) + i;
        if (all_init(id, off, 1u)) { uint8_t x = s->t[i]; check_typed(id, off, &x, 1u); }
        load(id, off, 1u);
    }
    off = offsetof(struct S2, q);
    if (all_init(id, off, 8u)) { uint64_t x = s->q; check_typed(id, off, &x, 8u); }
    load(id, off, 8u);
}

static void sc_struct_rw(void) {
    struct S1 s1a, s1b;
    struct S2 s2a;
    struct S1 *h1;
    struct S2 *h2;
    struct S1 *s1p[3];
    int s1id[3];
    int s2id[2];
    struct S2 *s2p[2];
    int step;
    size_t i, j;

    begin_scenario("struct_rw");
    h1 = (struct S1 *)malloc(sizeof *h1);
    h2 = (struct S2 *)malloc(sizeof *h2);
    if (h1 == NULL || h2 == NULL) {
        fail("malloc");
    }
    s1p[0] = &s1a;
    s1p[1] = &s1b;
    s1p[2] = h1;
    s1id[0] = decl(&s1a, sizeof s1a, 'L');
    s1id[1] = decl(&s1b, sizeof s1b, 'L');
    s1id[2] = decl(h1, sizeof *h1, 'H');
    s2p[0] = &s2a;
    s2p[1] = h2;
    s2id[0] = decl(&s2a, sizeof s2a, 'L');
    s2id[1] = decl(h2, sizeof *h2, 'H');

    for (step = 0; step < 18; step++) {
        switch (rnd_below(8u)) {
            case 0:
            case 1:
                i = rnd_below(3u);
                s1_store(s1p[i], s1id[i]);
                break;
            case 2:
                i = rnd_below(2u);
                s2_store(s2p[i], s2id[i]);
                break;
            case 3:
                /* byte-view read anywhere in a struct (padding gives U) */
                if (rnd_below(2u) == 0u) {
                    rand_load(s1id[rnd_below(3u)]);
                } else {
                    rand_load(s2id[rnd_below(2u)]);
                }
                break;
            case 4:
                /* whole-struct copy between distinct S1 objects */
                i = rnd_below(3u);
                j = (i + 1u + rnd_below(2u)) % 3u;
                if (rnd_below(2u) == 0u || !s1_members_init(s1id[j])) {
                    op_copy(s1id[i], 0u, s1id[j], 0u, sizeof(struct S1));
                } else {
                    *s1p[i] = *s1p[j];
                    record_copy('C', s1id[i], 0u, s1id[j], 0u, sizeof(struct S1));
                }
                break;
            case 5:
                /* member-level copy between distinct S1 objects */
                i = rnd_below(3u);
                j = (i + 1u + rnd_below(2u)) % 3u;
                switch (rnd_below(3u)) {
                    case 0: op_copy(s1id[i], offsetof(struct S1, d), s1id[j],
                                    offsetof(struct S1, d), sizeof(uint64_t)); break;
                    case 1: op_copy(s1id[i], offsetof(struct S1, b), s1id[j],
                                    offsetof(struct S1, b), sizeof(uint32_t)); break;
                    default: op_copy(s1id[i], offsetof(struct S1, c), s1id[j],
                                     offsetof(struct S1, c), sizeof(uint16_t)); break;
                }
                break;
            case 6:
                /* whole-struct copy between the two S2 objects */
                i = rnd_below(2u);
                op_copy(s2id[i], 0u, s2id[1u - i], 0u, sizeof(struct S2));
                break;
            default:
                i = rnd_below(3u);
                s1_load_members(s1p[i], s1id[i]);
                break;
        }
    }
    for (i = 0; i < 3u; i++) {
        s1_load_members(s1p[i], s1id[i]);
    }
    for (i = 0; i < 2u; i++) {
        s2_load_members(s2p[i], s2id[i]);
    }
    end_scenario();
}

/* ------------------------------------------------------------------------
   array_rw
   ------------------------------------------------------------------------ */

typedef struct {
    int id;
    void *p;
    size_t esz;
    size_t n;
    int typed_only;   /* heap typed arrays: no byte-level stores */
} arr_t;

static void arr_store(const arr_t *a, size_t i) {
    uint64_t v = rnd_value(a->esz);
    switch (a->esz) {
        case 1: ((uint8_t *)a->p)[i] = (uint8_t)v; break;
        case 2: ((uint16_t *)a->p)[i] = (uint16_t)v; break;
        case 4: ((uint32_t *)a->p)[i] = (uint32_t)v; break;
        default: ((uint64_t *)a->p)[i] = v; break;
    }
    mark_store(a->id, i * a->esz, a->esz);
}

static void arr_load(const arr_t *a, size_t i) {
    size_t off = i * a->esz;
    if (all_init(a->id, off, a->esz)) {
        switch (a->esz) {
            case 1: { uint8_t x = ((const uint8_t *)a->p)[i]; check_typed(a->id, off, &x, 1u); break; }
            case 2: { uint16_t x = ((const uint16_t *)a->p)[i]; check_typed(a->id, off, &x, 2u); break; }
            case 4: { uint32_t x = ((const uint32_t *)a->p)[i]; check_typed(a->id, off, &x, 4u); break; }
            default: { uint64_t x = ((const uint64_t *)a->p)[i]; check_typed(a->id, off, &x, 8u); break; }
        }
    }
    load(a->id, off, a->esz);
}

static void sc_array_rw(void) {
    uint8_t l8[24];
    uint16_t l16[12];
    uint32_t l32[10];
    uint64_t l64[6];
    arr_t arrs[5];
    void *hp;
    size_t hn, hesz, i, k;
    int step;

    begin_scenario("array_rw");
    if (rnd_below(2u) == 0u) {
        arrs[0].p = l8; arrs[0].n = 24u; arrs[0].id = decl(l8, sizeof l8, 'L');
    } else {
        arrs[0].p = g_u8; arrs[0].n = 32u; arrs[0].id = decl(g_u8, sizeof g_u8, 'G');
    }
    arrs[0].esz = 1u;
    if (rnd_below(2u) == 0u) {
        arrs[1].p = l16; arrs[1].n = 12u; arrs[1].id = decl(l16, sizeof l16, 'L');
    } else {
        arrs[1].p = g_u16; arrs[1].n = 16u; arrs[1].id = decl(g_u16, sizeof g_u16, 'G');
    }
    arrs[1].esz = 2u;
    if (rnd_below(2u) == 0u) {
        arrs[2].p = l32; arrs[2].n = 10u; arrs[2].id = decl(l32, sizeof l32, 'L');
    } else {
        arrs[2].p = g_u32; arrs[2].n = 8u; arrs[2].id = decl(g_u32, sizeof g_u32, 'G');
    }
    arrs[2].esz = 4u;
    if (rnd_below(2u) == 0u) {
        arrs[3].p = l64; arrs[3].n = 6u; arrs[3].id = decl(l64, sizeof l64, 'L');
    } else {
        arrs[3].p = g_u64; arrs[3].n = 4u; arrs[3].id = decl(g_u64, sizeof g_u64, 'G');
    }
    arrs[3].esz = 8u;
    for (k = 0; k < 4u; k++) {
        arrs[k].typed_only = 0;
    }
    /* heap array used only through its single element type */
    hesz = (size_t)1u << rnd_below(4u);
    hn = 2u + rnd_below(11u);
    hp = malloc(hn * hesz);
    if (hp == NULL) {
        fail("malloc");
    }
    arrs[4].p = hp;
    arrs[4].n = hn;
    arrs[4].esz = hesz;
    arrs[4].typed_only = 1;
    arrs[4].id = decl(hp, hn * hesz, 'H');

    for (step = 0; step < 24; step++) {
        const arr_t *a = &arrs[rnd_below(5u)];
        switch (rnd_below(6u)) {
            case 0:
            case 1:
                arr_store(a, rnd_below(a->n));
                break;
            case 2:
            case 3:
                arr_load(a, rnd_below(a->n));
                break;
            case 4:
                rand_load(a->id);
                break;
            default:
                if (a->typed_only) {
                    arr_store(a, rnd_below(a->n));
                } else {
                    rand_store(a->id);
                }
                break;
        }
    }
    for (k = 0; k < 5u; k++) {
        for (i = 0; i < arrs[k].n; i++) {
            arr_load(&arrs[k], i);
        }
    }
    end_scenario();
}

/* ------------------------------------------------------------------------
   partial_overwrite
   ------------------------------------------------------------------------ */

static void sc_partial_overwrite(void) {
    unsigned char la[32];
    uint64_t w;
    int buf, iw, rep, k;
    size_t size, off, n, sub, j;

    begin_scenario("partial_overwrite");
    buf = new_buffer(1, la, sizeof la, g_buf1, sizeof g_buf1, 16u, 48u);
    iw = decl(&w, sizeof w, 'L');
    size = obj_size(buf);
    for (rep = 0; rep < 3; rep++) {
        if (rnd_below(2u) == 0u) {
            /* narrow stores into an initialized wide value, wide read back */
            off = rnd_off(size, 8u);
            store_bytes(buf, off, 8u, rnd_value(8u));
            for (k = (int)rnd_below(3u); k >= 0; k--) {
                n = rnd_width(4u);
                sub = off + rnd_below(8u - n + 1u);
                store_bytes(buf, sub, n, rnd_value(n));
            }
            load(buf, off, 8u);
            load(buf, off, 4u);
            load(buf, off + 4u, 4u);
            n = rnd_width(4u);
            load(buf, off + rnd_below(8u - n + 1u), n);
        } else {
            /* narrow stores into a possibly fresh range, wide read (U on gaps),
               then fill the range byte-wise and read again */
            off = rnd_off(size, 8u);
            for (k = (int)rnd_below(3u); k >= 0; k--) {
                n = rnd_width(4u);
                sub = off + rnd_below(8u - n + 1u);
                store_bytes(buf, sub, n, rnd_value(n));
            }
            load(buf, off, 8u);
            load(buf, off, 2u);
            load(buf, off + 6u, 2u);
            for (j = 0; j < 8u; j++) {
                if (!all_init(buf, off + j, 1u)) {
                    store_bytes(buf, off + j, 1u, rnd_value(1u));
                }
            }
            load(buf, off, 8u);
        }
    }
    /* typed wide store, narrow byte-level overwrite, typed wide load */
    w = rnd_value(8u);
    mark_store(iw, 0u, 8u);
    n = rnd_width(4u);
    sub = rnd_off(8u, n);   /* separate statements: argument order is unspecified */
    store_bytes(iw, sub, n, rnd_value(n));
    {
        uint64_t x = w;
        check_typed(iw, 0u, &x, 8u);
    }
    load(iw, 0u, 8u);
    load(iw, 0u, 4u);
    load(iw, 4u, 4u);
    end_scenario();
}

/* ------------------------------------------------------------------------
   uninit_read
   ------------------------------------------------------------------------ */

static void sc_uninit_read(void) {
    unsigned char la[64];
    unsigned char lb[16];
    int buf, small, k;

    begin_scenario("uninit_read");
    buf = new_buffer(0, la, sizeof la, NULL, 0u, 8u, 64u);
    small = new_buffer(0, lb, sizeof lb, NULL, 0u, 1u, 16u);
    for (k = (int)rnd_below(5u); k > 0; k--) {
        rand_store(buf);
    }
    if (rnd_below(2u) == 0u) {
        rand_store(small);
    }
    for (k = 0; k < 12; k++) {
        rand_load(buf);
    }
    for (k = 0; k < 3; k++) {
        rand_load(small);
    }
    end_scenario();
}

/* ------------------------------------------------------------------------
   memcpy_cross
   ------------------------------------------------------------------------ */

static void sc_memcpy_cross(void) {
    unsigned char la[32];
    int ids[3];
    int k, step;
    size_t n, maxn, doff, soff, size, d, s;

    begin_scenario("memcpy_cross");
    ids[0] = decl(g_buf2, sizeof g_buf2, 'G');
    ids[1] = decl(la, sizeof la, 'L');
    ids[2] = heap_new(8u + rnd_below(41u));
    for (k = 0; k < 6; k++) {
        rand_store(ids[1u + rnd_below(2u)]);
    }
    for (step = 0; step < 8; step++) {
        if (rnd_below(5u) == 0u) {
            /* disjoint copy inside one object */
            d = rnd_below(3u);
            size = obj_size(ids[d]);
            n = 1u + rnd_below(size / 2u);
            soff = rnd_below(size - 2u * n + 1u);
            doff = soff + n + rnd_below(size - soff - 2u * n + 1u);
            if (rnd_below(2u) == 0u) {
                size_t t = soff;
                soff = doff;
                doff = t;
            }
            op_copy(ids[d], doff, ids[d], soff, n);
        } else {
            d = rnd_below(3u);
            s = (d + 1u + rnd_below(2u)) % 3u;
            maxn = obj_size(ids[d]);
            if (obj_size(ids[s]) < maxn) {
                maxn = obj_size(ids[s]);
            }
            n = 1u + rnd_below(maxn);
            doff = rnd_below(obj_size(ids[d]) - n + 1u);
            soff = rnd_below(obj_size(ids[s]) - n + 1u);
            op_copy(ids[d], doff, ids[s], soff, n);
        }
        /* read inside the destination range */
        {
            size_t w = rnd_width(n);
            load(ids[d], doff + rnd_below(n - w + 1u), w);
        }
        rand_load(ids[d]);
        if (rnd_below(3u) == 0u) {
            rand_store(ids[rnd_below(3u)]);
        }
    }
    end_scenario();
}

/* ------------------------------------------------------------------------
   memmove_overlap
   ------------------------------------------------------------------------ */

static void sc_memmove_overlap(void) {
    unsigned char la[48];
    int buf, k, step;
    size_t size, n, soff, doff, lo, hi;

    begin_scenario("memmove_overlap");
    buf = new_buffer(1, la, sizeof la, g_buf0, sizeof g_buf0, 16u, 64u);
    size = obj_size(buf);
    for (k = 0; k < 6; k++) {
        rand_store(buf);
    }
    for (step = 0; step < 8; step++) {
        n = 2u + rnd_below(size / 2u - 1u);
        soff = rnd_below(size - n + 1u);
        lo = soff + 1u > n ? soff + 1u - n : 0u;
        hi = soff + n - 1u < size - n ? soff + n - 1u : size - n;
        switch (rnd_below(3u)) {
            case 0: /* forward: dst after src */
                doff = soff < hi ? soff + 1u + rnd_below(hi - soff) : soff;
                break;
            case 1: /* backward: dst before src */
                doff = lo < soff ? lo + rnd_below(soff - lo) : soff;
                break;
            default:
                doff = lo + rnd_below(hi - lo + 1u);
                break;
        }
        op_move(buf, doff, buf, soff, n);
        {
            size_t w = rnd_width(n);
            load(buf, doff + rnd_below(n - w + 1u), w);
        }
        rand_load(buf);
        if (rnd_below(3u) == 0u) {
            rand_store(buf);
        }
    }
    scan_obj(buf);
    end_scenario();
}

/* ------------------------------------------------------------------------
   alias_check
   ------------------------------------------------------------------------ */

static void sc_alias_check(void) {
    unsigned char la[32];
    unsigned char lb[24];
    int ids[3];
    int step, a, b, r;
    size_t sa, sb, oa, ob, la_, lb_, delta;

    begin_scenario("alias_check");
    ids[0] = new_buffer(1, la, sizeof la, g_buf1, sizeof g_buf1, 8u, 48u);
    ids[1] = heap_new(4u + rnd_below(37u));
    ids[2] = decl(lb, sizeof lb, 'L');
    for (step = 0; step < 16; step++) {
        a = ids[rnd_below(3u)];
        sa = obj_size(a);
        if (rnd_below(4u) == 0u) {
            b = ids[rnd_below(3u)];
        } else {
            b = a;
        }
        sb = obj_size(b);
        if (rnd_below(2u) == 0u) {
            /* access-sized ranges: also exercise the alias with a store
               through one range and a load through the other */
            la_ = rnd_width(sa);
            lb_ = rnd_width(sb);
        } else {
            la_ = 1u + rnd_below(sa < 16u ? sa : 16u);
            lb_ = 1u + rnd_below(sb < 16u ? sb : 16u);
        }
        oa = rnd_below(sa - la_ + 1u);
        switch (rnd_below(3u)) {
            case 0:
                ob = rnd_below(sb - lb_ + 1u);
                break;
            case 1:
                /* force a near range when possible */
                delta = rnd_below(la_ + lb_);
                ob = oa + delta >= lb_ ? oa + delta - lb_ + 1u : 0u;
                if (ob > sb - lb_) {
                    ob = sb - lb_;
                }
                break;
            default:
                ob = oa <= sb - lb_ ? oa : sb - lb_;
                if (rnd_below(2u) == 0u && b == a) {
                    lb_ = la_;
                    ob = oa;
                }
                break;
        }
        r = op_overlap(a, oa, la_, b, ob, lb_);
        if (r != 2 && r != 1 && b != a) {
            /* distinct bases: a store through one never affects the other */
            if ((la_ == 1u || la_ == 2u || la_ == 4u || la_ == 8u)
                && (lb_ == 1u || lb_ == 2u || lb_ == 4u || lb_ == 8u)) {
                load(b, ob, lb_);
            }
        }
        if ((la_ == 1u || la_ == 2u || la_ == 4u || la_ == 8u)
            && (lb_ == 1u || lb_ == 2u || lb_ == 4u || lb_ == 8u)
            && rnd_below(2u) == 0u) {
            store_bytes(a, oa, la_, rnd_value(la_));
            load(b, ob, lb_);
        }
    }
    end_scenario();
}

/* ------------------------------------------------------------------------
   multi_alloc
   ------------------------------------------------------------------------ */

static void sc_multi_alloc(void) {
    unsigned char la[16];
    unsigned char lb[24];
    int ids[8];
    int nids = 0, k, nheap, step;
    size_t i, j;

    begin_scenario("multi_alloc");
    nheap = 3 + (int)rnd_below(4u);
    for (k = 0; k < nheap; k++) {
        ids[nids++] = heap_new(4u + rnd_below(37u));
    }
    ids[nids++] = decl(la, sizeof la, 'L');
    ids[nids++] = decl(lb, sizeof lb, 'L');
    /* distinct pattern per object: byte j of object k holds 16*k + j */
    for (k = 0; k < nids; k++) {
        size_t size = obj_size(ids[k]);
        for (j = 0; j < size; j += 4u) {
            if (rnd_below(3u) != 0u) {
                size_t n = size - j >= 4u ? 4u : 1u;
                uint64_t v = 0u;
                for (i = 0; i < n; i++) {
                    v |= (uint64_t)((16u * (unsigned)k + j + i) & 0xffu) << (8u * i);
                }
                store_bytes(ids[k], j, n, v);
            }
        }
    }
    for (step = 0; step < 10; step++) {
        k = (int)rnd_below((size_t)nids);
        if (!objs[ids[k]].live) {
            continue;
        }
        switch (rnd_below(4u)) {
            case 0:
                rand_store(ids[k]);
                break;
            case 1:
                if (objs[ids[k]].kind == 'H' && rnd_below(3u) == 0u) {
                    op_free(ids[k]);
                } else {
                    rand_load(ids[k]);
                }
                break;
            default:
                rand_load(ids[k]);
                break;
        }
    }
    for (k = 0; k < nids; k++) {
        if (objs[ids[k]].live) {
            scan_obj(ids[k]);
        }
    }
    end_scenario();
}

/* ------------------------------------------------------------------------
   free_realloc
   ------------------------------------------------------------------------ */

static int op_realloc(int id, size_t newsize) {
    obj_t *o = get_obj(id, 0u, 0u);
    size_t oldsize = o->size;
    void *np;
    int nid;
    if (o->kind != 'H' || newsize == 0u) {
        fail("realloc");
    }
    np = realloc(o->p, newsize);
    if (np == NULL) {
        fail("realloc failed");
    }
    /* The old block is dead from now on; only its shadow map is used. */
    o->p = NULL;
    nid = ++nobjs;
    if (nid > MAX_OBJS || newsize > MAX_OBJ_SIZE) {
        fail("realloc registry");
    }
    objs[nid].p = (unsigned char *)np;
    objs[nid].size = newsize;
    objs[nid].kind = 'H';
    objs[nid].live = 1;
    memset(objs[nid].init, 0, sizeof objs[nid].init);
    memcpy(objs[nid].init, o->init, oldsize < newsize ? oldsize : newsize);
    printf("B %d %lu H\n", nid, (unsigned long)newsize);
    printf("C %d 0 %d 0 %lu\n", nid, id, (unsigned long)(oldsize < newsize ? oldsize : newsize));
    o->live = 0;
    printf("F %d\n", id);
    return nid;
}

static void sc_free_realloc(void) {
    int a, b, k, round;
    size_t size;

    begin_scenario("free_realloc");
    a = heap_new(4u + rnd_below(29u));
    for (k = 0; k < 4; k++) {
        rand_store(a);
    }
    rand_load(a);
    rand_load(a);
    op_free(a);
    b = heap_new(4u + rnd_below(29u));
    rand_load(b);
    for (k = 0; k < 3; k++) {
        rand_store(b);
    }
    rand_load(b);
    for (round = 0; round < 2; round++) {
        size = obj_size(b);
        if (rnd_below(2u) == 0u && size > 2u) {
            size = 1u + rnd_below(size - 1u);          /* shrink */
        } else {
            size = size + 1u + rnd_below(40u);         /* grow */
        }
        b = op_realloc(b, size);
        scan_obj(b);
        rand_store(b);
        rand_load(b);
    }
    /* a fresh allocation after the frees gets a new base id */
    a = heap_new(1u + rnd_below(16u));
    rand_store(a);
    scan_obj(a);
    scan_obj(b);
    if (rnd_below(2u) == 0u) {
        op_free(b);
    }
    end_scenario();
}

/* ------------------------------------------------------------------------
   main
   ------------------------------------------------------------------------ */

int main(void) {
    int i;
    for (i = 0; i < SCEN_PER_TAG; i++) sc_scalar_rw();
    for (i = 0; i < SCEN_PER_TAG; i++) sc_struct_rw();
    for (i = 0; i < SCEN_PER_TAG; i++) sc_array_rw();
    for (i = 0; i < SCEN_PER_TAG; i++) sc_partial_overwrite();
    for (i = 0; i < SCEN_PER_TAG; i++) sc_uninit_read();
    for (i = 0; i < SCEN_PER_TAG; i++) sc_memcpy_cross();
    for (i = 0; i < SCEN_PER_TAG; i++) sc_memmove_overlap();
    for (i = 0; i < SCEN_PER_TAG; i++) sc_alias_check();
    for (i = 0; i < SCEN_PER_TAG; i++) sc_multi_alloc();
    for (i = 0; i < SCEN_PER_TAG; i++) sc_free_realloc();
    if (fflush(stdout) != 0 || ferror(stdout)) {
        return 1;
    }
    return 0;
}
