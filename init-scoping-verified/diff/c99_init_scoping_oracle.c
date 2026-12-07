/* Real C99 ground-truth oracle for InitScoping_core verification.
 *
 * 38 strictly UB-free C99 programs exercising:
 *   - Global & static initialization (zero, scalar, const/volatile, nested
 *     structs, partial initializers, designated initializers, unions,
 *     bitfields, nested arrays, string literals, flexible array members,
 *     global pointers, self-referential static structs, function pointers,
 *     byte-order inspection, compound literals).
 *   - Local & call scoping (nested block shadowing, loop-block re-init,
 *     goto multi-block unwind, switch blocks, local static persistence,
 *     passing local addresses to callees, clearing escaping global pointers,
 *     direct and mutual recursion with outer-frame local preservation).
 *
 * Build contract:
 *   gcc -std=c99 -O2/-O0 -Wall -Wextra -Werror
 *   clang -std=c99 -O2/-O0 -Wall -Wextra -Werror
 *   clang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=undefined,address
 *     -fno-sanitize-recover=all
 * All builds produce byte-identical stdout with zero sanitizer findings.
 * Under __FRAMAC__, each program exposes entry point eva_prog_<id>() calling
 * Frama_C_show_each_s0..s7 for direct Eva differential verification.
 */

#include <stddef.h>
#include <stdint.h>

#ifdef __FRAMAC__
#include <__fc_builtin.h>
extern void Frama_C_show_each_s0(long long);
extern void Frama_C_show_each_s1(long long);
extern void Frama_C_show_each_s2(long long);
extern void Frama_C_show_each_s3(long long);
extern void Frama_C_show_each_s4(long long);
extern void Frama_C_show_each_s5(long long);
extern void Frama_C_show_each_s6(long long);
extern void Frama_C_show_each_s7(long long);
#define OBS0(id, v) Frama_C_show_each_s0((long long)(v))
#define OBS1(id, v) Frama_C_show_each_s1((long long)(v))
#define OBS2(id, v) Frama_C_show_each_s2((long long)(v))
#define OBS3(id, v) Frama_C_show_each_s3((long long)(v))
#define OBS4(id, v) Frama_C_show_each_s4((long long)(v))
#define OBS5(id, v) Frama_C_show_each_s5((long long)(v))
#define OBS6(id, v) Frama_C_show_each_s6((long long)(v))
#define OBS7(id, v) Frama_C_show_each_s7((long long)(v))
#define ND_INT(lo, hi, conc) Frama_C_interval((lo), (hi))
#else
#include <stdio.h>
static int g_oracle_records = 0;
static void oracle_emit(int id, int slot, long long val) {
    printf("R %d %d %lld\n", id, slot, val);
    g_oracle_records = g_oracle_records + 1;
}
#define OBS0(id, v) oracle_emit((id), 0, (long long)(v))
#define OBS1(id, v) oracle_emit((id), 1, (long long)(v))
#define OBS2(id, v) oracle_emit((id), 2, (long long)(v))
#define OBS3(id, v) oracle_emit((id), 3, (long long)(v))
#define OBS4(id, v) oracle_emit((id), 4, (long long)(v))
#define OBS5(id, v) oracle_emit((id), 5, (long long)(v))
#define OBS6(id, v) oracle_emit((id), 6, (long long)(v))
#define OBS7(id, v) oracle_emit((id), 7, (long long)(v))
#define ND_INT(lo, hi, conc) (conc)
#endif

/* ======================================================================== */
/* 1. Zero-initialized and tentative global scalars                         */
/* ======================================================================== */
/* PROG-BEGIN id=1 name=init_zero_scalars */
int g01_tentative;
static signed char g01_sc;
static unsigned short g01_us;
static long long g01_ll;
static int *g01_ptr;

void eva_prog_1(void) {
    OBS0(1, g01_tentative);
    OBS1(1, (int)g01_sc);
    OBS2(1, (int)g01_us);
    OBS3(1, g01_ll);
    OBS4(1, g01_ptr == (int *)0 ? 1 : 0);
}
/* PROG-END id=1 */

/* ======================================================================== */
/* 2. Nonzero signed/unsigned/64-bit global scalars                         */
/* ======================================================================== */
/* PROG-BEGIN id=2 name=init_nonzero_scalars */
static signed char g02_sc = -42;
static unsigned char g02_uc = 250u;
static short g02_s = -12345;
static uint32_t g02_u32 = 0x12345678u;
static int64_t g02_i64 = -1000000000000LL;

void eva_prog_2(void) {
    OBS0(2, (int)g02_sc);
    OBS1(2, (int)g02_uc);
    OBS2(2, (int)g02_s);
    OBS3(2, (long long)g02_u32);
    OBS4(2, (long long)g02_i64);
}
/* PROG-END id=2 */

/* ======================================================================== */
/* 3. const, volatile, and const volatile globals                           */
/* ======================================================================== */
/* PROG-BEGIN id=3 name=init_const_volatile */
static const int g03_c = 77;
static const int g03_carr[4] = {10, 20, 30, 40};
static volatile int g03_v = 13;
static const volatile int g03_cv = 99;

void eva_prog_3(void) {
    int v_read = g03_v;
    int cv_read = g03_cv;
    OBS0(3, g03_c);
    OBS1(3, g03_carr[0] + g03_carr[3]);
    OBS2(3, v_read);
    OBS3(3, cv_read);
}
/* PROG-END id=3 */

/* ======================================================================== */
/* 4. Multi-level nested structs with alignment padding                     */
/* ======================================================================== */
/* PROG-BEGIN id=4 name=init_struct_nested */
typedef struct {
    unsigned char tag;
    int val;
    short code;
} s04_leaf_t;

typedef struct {
    char prefix;
    s04_leaf_t left;
    s04_leaf_t right;
    uint64_t stamp;
} s04_node_t;

static const s04_node_t g04_node = {
    'A',
    {1u, -500, 12},
    {2u, 900, -34},
    0x0000000200000003ULL
};

void eva_prog_4(void) {
    OBS0(4, (int)g04_node.prefix);
    OBS1(4, (int)g04_node.left.tag + g04_node.left.val);
    OBS2(4, g04_node.right.val + (int)g04_node.right.code);
    OBS3(4, (long long)g04_node.stamp);
    OBS4(4, (long long)(sizeof(s04_node_t) >= 24u ? 1 : 0));
}
/* PROG-END id=4 */

/* ======================================================================== */
/* 5. Partial struct initializers (implicit zero-fill of omitted fields)    */
/* ======================================================================== */
/* PROG-BEGIN id=5 name=init_struct_partial */
typedef struct {
    int a;
    int b;
    struct {
        int x;
        int y;
    } inner;
    int arr[4];
} s05_partial_t;

static const s05_partial_t g05_p1 = { .a = 11 };
static const s05_partial_t g05_p2 = { .a = 5, .b = 6, .inner = { .x = 7 } };

void eva_prog_5(void) {
    OBS0(5, g05_p1.a);
    OBS1(5, g05_p1.b + g05_p1.inner.x + g05_p1.inner.y + g05_p1.arr[3]);
    OBS2(5, g05_p2.a + g05_p2.b + g05_p2.inner.x);
    OBS3(5, g05_p2.inner.y + g05_p2.arr[0] + g05_p2.arr[2]);
}
/* PROG-END id=5 */

/* ======================================================================== */
/* 6. Designated struct initializers (out-of-order & nested)                */
/* ======================================================================== */
/* PROG-BEGIN id=6 name=init_struct_designated */
typedef struct {
    int a;
    struct {
        short p;
        short q;
    } sub;
    int arr[3];
    int z;
} s06_desig_t;

static const s06_desig_t g06_d = {
    .z = 99,
    .sub = { .q = 22 },
    .arr = { [2] = 77 },
    .a = 11
};

void eva_prog_6(void) {
    OBS0(6, g06_d.a);
    OBS1(6, (int)g06_d.sub.p * 100 + (int)g06_d.sub.q);
    OBS2(6, g06_d.arr[0] + g06_d.arr[1] + g06_d.arr[2]);
    OBS3(6, g06_d.z);
}
/* PROG-END id=6 */

/* ======================================================================== */
/* 7. Union first-member initialization and trailing zero-fill              */
/* ======================================================================== */
/* PROG-BEGIN id=7 name=init_union_first_member */
typedef union {
    unsigned char small_b;
    uint32_t wide_u;
    unsigned char raw[4];
} u07_t;

static const u07_t g07_u = { 0x5Au };

void eva_prog_7(void) {
    OBS0(7, (int)g07_u.small_b);
    OBS1(7, (int)g07_u.raw[0]);
    OBS2(7, (int)g07_u.raw[1]);
    OBS3(7, (int)g07_u.raw[2]);
    OBS4(7, (int)g07_u.raw[3]);
}
/* PROG-END id=7 */

/* ======================================================================== */
/* 8. Designated union initializer & union nested in struct                 */
/* ======================================================================== */
/* PROG-BEGIN id=8 name=init_union_designated */
typedef union {
    uint16_t h;
    uint32_t w;
    unsigned char bytes[4];
} u08_t;

typedef struct {
    int kind;
    u08_t payload;
} s08_tagged_t;

static const s08_tagged_t g08_t1 = { .kind = 1, .payload = { .w = 0x04030201u } };
static const s08_tagged_t g08_t2 = { .kind = 2, .payload = { .h = 0x0605u } };

void eva_prog_8(void) {
    OBS0(8, g08_t1.kind);
    OBS1(8, (long long)g08_t1.payload.w);
    OBS2(8, g08_t2.kind);
    OBS3(8, (int)g08_t2.payload.h);
    OBS4(8, (int)g08_t2.payload.bytes[2] + (int)g08_t2.payload.bytes[3]);
}
/* PROG-END id=8 */

/* ======================================================================== */
/* 9. Union byte-alias inspection (little-endian x86_64 concrete check)     */
/* ======================================================================== */
/* PROG-BEGIN id=9 name=init_union_byte_alias */
typedef union {
    uint32_t u;
    unsigned char b[4];
} u09_endian_t;

static const u09_endian_t g09_u = { .u = 0x11223344u };

void eva_prog_9(void) {
    OBS0(9, (int)g09_u.b[0]);
    OBS1(9, (int)g09_u.b[1]);
    OBS2(9, (int)g09_u.b[2]);
    OBS3(9, (int)g09_u.b[3]);
}
/* PROG-END id=9 */

/* ======================================================================== */
/* 10. 1D array partial initializer + nondet indexed read                   */
/* ======================================================================== */
/* PROG-BEGIN id=10 name=init_array_1d_partial */
static const int g10_arr[8] = {3, 6, 9};

static void prog_10_impl(int idx) {
    OBS0(10, g10_arr[0] + g10_arr[2]);
    OBS1(10, g10_arr[3] + g10_arr[7]);
    OBS2(10, g10_arr[idx]);
}

void eva_prog_10(void) {
    int idx = ND_INT(0, 7, 2);
    prog_10_impl(idx);
}
/* PROG-END id=10 */

/* ======================================================================== */
/* 11. 2D and 3D nested arrays (braced & flat partial initializers)         */
/* ======================================================================== */
/* PROG-BEGIN id=11 name=init_array_2d_nested */
static const int g11_mat[3][4] = {
    {1, 2},
    {5, 6, 7, 8}
};
static const int g11_cube[2][2][2] = {
    { {10, 20}, {30} },
    { {40} }
};

void eva_prog_11(void) {
    OBS0(11, g11_mat[0][1] + g11_mat[0][2] + g11_mat[0][3]);
    OBS1(11, g11_mat[1][3] + g11_mat[2][0] + g11_mat[2][3]);
    OBS2(11, g11_cube[0][0][1] + g11_cube[0][1][0] + g11_cube[0][1][1]);
    OBS3(11, g11_cube[1][0][0] + g11_cube[1][0][1] + g11_cube[1][1][1]);
}
/* PROG-END id=11 */

/* ======================================================================== */
/* 12. Designated array initializers with implicit zero gaps                */
/* ======================================================================== */
/* PROG-BEGIN id=12 name=init_array_designated */
static const int g12_sparse[10] = {
    [1] = 100,
    [4] = 400,
    [5] = 500,
    [9] = 900
};

void eva_prog_12(void) {
    int sum = 0;
    for (int i = 0; i < 10; i++) {
        sum += g12_sparse[i];
    }
    OBS0(12, g12_sparse[0] + g12_sparse[2] + g12_sparse[8]);
    OBS1(12, g12_sparse[1] + g12_sparse[4]);
    OBS2(12, g12_sparse[5] + g12_sparse[9]);
    OBS3(12, sum);
}
/* PROG-END id=12 */

/* ======================================================================== */
/* 13. Array of structs with nested designated initializers                 */
/* ======================================================================== */
/* PROG-BEGIN id=13 name=init_array_of_structs */
typedef struct {
    int id;
    int weights[2];
} s13_item_t;

static const s13_item_t g13_items[4] = {
    [0] = { .id = 10, .weights = { 1, 2 } },
    [2] = { .id = 30, .weights = { [1] = 9 } }
};

void eva_prog_13(void) {
    OBS0(13, g13_items[0].id + g13_items[0].weights[0] + g13_items[0].weights[1]);
    OBS1(13, g13_items[1].id + g13_items[1].weights[0] + g13_items[1].weights[1]);
    OBS2(13, g13_items[2].id + g13_items[2].weights[0] + g13_items[2].weights[1]);
    OBS3(13, g13_items[3].id);
}
/* PROG-END id=13 */

/* ======================================================================== */
/* 14. Unsigned bitfields packed across byte boundaries                     */
/* ======================================================================== */
/* PROG-BEGIN id=14 name=init_bitfield_unsigned */
typedef struct {
    unsigned int a : 3;
    unsigned int b : 5;
    unsigned int c : 12;
    unsigned int d : 4;
    unsigned int e : 8;
} s14_ubf_t;

static const s14_ubf_t g14_bf = { 5u, 27u, 0xABCu, 13u, 0xE5u };

void eva_prog_14(void) {
    OBS0(14, (int)g14_bf.a);
    OBS1(14, (int)g14_bf.b);
    OBS2(14, (int)g14_bf.c);
    OBS3(14, (int)g14_bf.d);
    OBS4(14, (int)g14_bf.e);
}
/* PROG-END id=14 */

/* ======================================================================== */
/* 15. Signed bitfields with two's-complement sign extension                */
/* ======================================================================== */
/* PROG-BEGIN id=15 name=init_bitfield_signed */
typedef struct {
    signed int s3 : 3;
    signed int s5 : 5;
    signed int s10 : 10;
    unsigned int u6 : 6;
} s15_sbf_t;

static const s15_sbf_t g15_bf = { -4, -1, -250, 42u };

void eva_prog_15(void) {
    OBS0(15, (int)g15_bf.s3);
    OBS1(15, (int)g15_bf.s5);
    OBS2(15, (int)g15_bf.s10);
    OBS3(15, (int)g15_bf.u6);
}
/* PROG-END id=15 */

/* ======================================================================== */
/* 16. Zero-width (:0) and unnamed padding bitfields                        */
/* ======================================================================== */
/* PROG-BEGIN id=16 name=init_bitfield_zero_width */
typedef struct {
    unsigned int lo : 4;
    unsigned int : 3;
    unsigned int mid : 5;
    unsigned int : 0;
    unsigned int hi : 7;
    signed int tail : 9;
} s16_zbf_t;

static const s16_zbf_t g16_bf = { 9u, 21u, 100u, -120 };

void eva_prog_16(void) {
    OBS0(16, (int)g16_bf.lo);
    OBS1(16, (int)g16_bf.mid);
    OBS2(16, (int)g16_bf.hi);
    OBS3(16, (int)g16_bf.tail);
}
/* PROG-END id=16 */

/* ======================================================================== */
/* 17. Partial bitfield initializer (omitted bitfields zero-filled)         */
/* ======================================================================== */
/* PROG-BEGIN id=17 name=init_bitfield_partial */
typedef struct {
    unsigned int f0 : 6;
    unsigned int f1 : 10;
    signed int f2 : 8;
    unsigned int f3 : 8;
} s17_pbf_t;

static const s17_pbf_t g17_bf = { .f0 = 33u, .f2 = -17 };

void eva_prog_17(void) {
    OBS0(17, (int)g17_bf.f0);
    OBS1(17, (int)g17_bf.f1);
    OBS2(17, (int)g17_bf.f2);
    OBS3(17, (int)g17_bf.f3);
}
/* PROG-END id=17 */

/* ======================================================================== */
/* 18. String literals & char array padding                                 */
/* ======================================================================== */
/* PROG-BEGIN id=18 name=init_string_literals */
static const char g18_s1[] = "hello";
static const char g18_s2[10] = "hi";
static const char g18_s3[4] = "abcd";
static const char *const g18_p = "world";

void eva_prog_18(void) {
    OBS0(18, (int)sizeof(g18_s1));
    OBS1(18, (int)(unsigned char)g18_s1[0] + (int)(unsigned char)g18_s1[5]);
    OBS2(18, (int)(unsigned char)g18_s2[1] + (int)(unsigned char)g18_s2[2] + (int)(unsigned char)g18_s2[9]);
    OBS3(18, (int)(unsigned char)g18_s3[0] + (int)(unsigned char)g18_s3[3]);
    OBS4(18, (int)(unsigned char)g18_p[0] + (int)(unsigned char)g18_p[4]);
}
/* PROG-END id=18 */

/* ======================================================================== */
/* 19. Array of string pointers and 2D char table                           */
/* ======================================================================== */
/* PROG-BEGIN id=19 name=init_string_array_ptrs */
static const char *const g19_ptrs[3] = { "alpha", "beta", "gamma" };
static const char g19_tbl[3][6] = { "cat", "dog" };

void eva_prog_19(void) {
    OBS0(19, (int)(unsigned char)g19_ptrs[0][0]);
    OBS1(19, (int)(unsigned char)g19_ptrs[1][3]);
    OBS2(19, (int)(unsigned char)g19_ptrs[2][4]);
    OBS3(19, (int)(unsigned char)g19_tbl[0][2] + (int)(unsigned char)g19_tbl[0][5]);
    OBS4(19, (int)(unsigned char)g19_tbl[2][0] + (int)(unsigned char)g19_tbl[2][5]);
}
/* PROG-END id=19 */

/* ======================================================================== */
/* 20. Flexible array member struct (strict C99 prefix initialization)      */
/* ======================================================================== */
/* PROG-BEGIN id=20 name=init_flex_array_struct */
typedef struct {
    int count;
    unsigned short flags;
    unsigned char payload[];
} s20_flex_t;

static const s20_flex_t g20_hdr = { .count = 7, .flags = 0x1234u };

void eva_prog_20(void) {
    OBS0(20, g20_hdr.count);
    OBS1(20, (int)g20_hdr.flags);
    OBS2(20, (long long)offsetof(s20_flex_t, payload));
    OBS3(20, (long long)(sizeof(s20_flex_t) >= offsetof(s20_flex_t, payload) ? 1 : 0));
}
/* PROG-END id=20 */

/* ======================================================================== */
/* 21. Global pointers, interior pointers, and pointer difference           */
/* ======================================================================== */
/* PROG-BEGIN id=21 name=init_global_pointers */
static int g21_arr[6] = {10, 20, 30, 40, 50, 60};
static int *const g21_p0 = &g21_arr[1];
static int *const g21_p1 = &g21_arr[4];
typedef struct { int x; int y; } s21_pair_t;
static s21_pair_t g21_pair = { 111, 222 };
static int *const g21_py = &g21_pair.y;

void eva_prog_21(void) {
    OBS0(21, *g21_p0);
    OBS1(21, *g21_p1);
    OBS2(21, (long long)(g21_p1 - g21_p0));
    OBS3(21, *g21_py);
}
/* PROG-END id=21 */

/* ======================================================================== */
/* 22. Self/mutually referential static linked list                         */
/* ======================================================================== */
/* PROG-BEGIN id=22 name=init_static_linked_list */
typedef struct s22_node {
    int val;
    const struct s22_node *next;
} s22_node_t;

static const s22_node_t g22_n3 = { 30, (const s22_node_t *)0 };
static const s22_node_t g22_n2 = { 20, &g22_n3 };
static const s22_node_t g22_n1 = { 10, &g22_n2 };

void eva_prog_22(void) {
    int sum = 0;
    int len = 0;
    const s22_node_t *cur = &g22_n1;
    while (cur != (const s22_node_t *)0) {
        sum += cur->val;
        len += 1;
        cur = cur->next;
    }
    OBS0(22, sum);
    OBS1(22, len);
}
/* PROG-END id=22 */

/* ======================================================================== */
/* 23. Global function pointer table dispatch                               */
/* ======================================================================== */
/* PROG-BEGIN id=23 name=init_func_ptr_table */
static int f23_add1(int x) { return x + 1; }
static int f23_mul2(int x) { return x * 2; }
static int f23_sub3(int x) { return x - 3; }

typedef int (*f23_fn_t)(int);
static const f23_fn_t g23_tbl[3] = { f23_add1, f23_mul2, f23_sub3 };

static void prog_23_impl(int k) {
    int r = g23_tbl[k](10);
    OBS0(23, g23_tbl[0](5));
    OBS1(23, g23_tbl[1](5));
    OBS2(23, g23_tbl[2](5));
    OBS3(23, r);
}

void eva_prog_23(void) {
    int k = ND_INT(0, 2, 1);
    prog_23_impl(k);
}
/* PROG-END id=23 */

/* ======================================================================== */
/* 24. Explicit byte-order inspection via unsigned char pointer             */
/* ======================================================================== */
/* PROG-BEGIN id=24 name=init_byte_order_le_check */
static const uint16_t g24_u16 = 0x0102u;
static const uint32_t g24_u32 = 0x11223344u;
static const uint64_t g24_u64 = 0x0102030405060708ULL;

void eva_prog_24(void) {
    const unsigned char *p16 = (const unsigned char *)&g24_u16;
    const unsigned char *p32 = (const unsigned char *)&g24_u32;
    const unsigned char *p64 = (const unsigned char *)&g24_u64;
    OBS0(24, (int)p16[0]);
    OBS1(24, (int)p16[1]);
    OBS2(24, (int)p32[0]);
    OBS3(24, (int)p32[3]);
    OBS4(24, (int)p64[0]);
    OBS5(24, (int)p64[7]);
}
/* PROG-END id=24 */

/* ======================================================================== */
/* 25. Function-local static variable persistence                           */
/* ======================================================================== */
/* PROG-BEGIN id=25 name=init_local_static_persist */
static int f25_counter(int delta) {
    static int s_acc = 100;
    s_acc += delta;
    return s_acc;
}

void eva_prog_25(void) {
    int r1 = f25_counter(5);
    int r2 = f25_counter(7);
    int r3 = f25_counter(-2);
    OBS0(25, r1);
    OBS1(25, r2);
    OBS2(25, r3);
}
/* PROG-END id=25 */

/* ======================================================================== */
/* 26. Local automatic partial compound initializer (C99 6.7.8p19 zero-fill)*/
/* ======================================================================== */
/* PROG-BEGIN id=26 name=init_local_compound_partial */
typedef struct {
    int a;
    int b;
    int arr[4];
} s26_loc_t;

static void prog_26_impl(int v) {
    s26_loc_t loc = { .a = v, .arr = { [2] = 5 } };
    int a2[5] = { 1, v };
    OBS0(26, loc.a);
    OBS1(26, loc.b);
    OBS2(26, loc.arr[0] + loc.arr[1] + loc.arr[2] + loc.arr[3]);
    OBS3(26, a2[0] + a2[1] + a2[2] + a2[3] + a2[4]);
}

void eva_prog_26(void) {
    int v = ND_INT(1, 5, 3);
    prog_26_impl(v);
}
/* PROG-END id=26 */

/* ======================================================================== */
/* 27. C99 compound literal initialization                                  */
/* ======================================================================== */
/* PROG-BEGIN id=27 name=init_compound_literal */
typedef struct {
    int x;
    int y;
    int z;
} s27_pt_t;

static int f27_sum_pt(const s27_pt_t *p) {
    return p->x * 100 + p->y * 10 + p->z;
}

void eva_prog_27(void) {
    int r1 = f27_sum_pt(&(s27_pt_t){ .x = 3, .z = 7 });
    s27_pt_t q = (s27_pt_t){ 4, 5, 6 };
    int r2 = f27_sum_pt(&q);
    OBS0(27, r1);
    OBS1(27, r2);
}
/* PROG-END id=27 */

/* ======================================================================== */
/* 28. Nested block shadowing (outer locals intact on inner exit)           */
/* ======================================================================== */
/* PROG-BEGIN id=28 name=scope_nested_shadowing */
void eva_prog_28(void) {
    int x = 10;
    int acc = 0;
    {
        int x = 20;
        acc += x;
        {
            int x = 30;
            acc += x;
        }
        acc += x;
    }
    acc += x;
    OBS0(28, x);
    OBS1(28, acc);
}
/* PROG-END id=28 */

/* ======================================================================== */
/* 29. Loop-block local re-initialization each iteration                    */
/* ======================================================================== */
/* PROG-BEGIN id=29 name=scope_loop_block_reinit */
void eva_prog_29(void) {
    int total = 0;
    int last_inner = 0;
    for (int i = 0; i < 5; i++) {
        int local_x = 10 + i;
        int *p = &local_x;
        *p = *p + 1;
        total += *p;
        last_inner = *p;
    }
    OBS0(29, total);
    OBS1(29, last_inner);
}
/* PROG-END id=29 */

/* ======================================================================== */
/* 30. Multi-block goto unwind (clean scope exit without dangling reads)    */
/* ======================================================================== */
/* PROG-BEGIN id=30 name=scope_goto_unwind */
static void prog_30_impl(int k) {
    int out = 0;
    {
        int a = 10;
        {
            int b = 20;
            int *pb = &b;
            if (k == 1) {
                out = a + *pb;
                goto done;
            }
            {
                int c = 30;
                out = a + b + c;
                if (k == 2) {
                    goto done;
                }
            }
        }
        out += a;
    }
done:
    OBS0(30, out);
}

void eva_prog_30(void) {
    int k = ND_INT(0, 2, 1);
    prog_30_impl(k);
}
/* PROG-END id=30 */

/* ======================================================================== */
/* 31. Switch block local scoping                                           */
/* ======================================================================== */
/* PROG-BEGIN id=31 name=scope_switch_block */
static void prog_31_impl(int sel) {
    int res = 0;
    switch (sel) {
    case 0: {
        int a = 11;
        res = a * 2;
        break;
    }
    case 1: {
        int b = 17;
        res = b + 3;
        break;
    }
    default: {
        int c = 25;
        res = c - 5;
        break;
    }
    }
    OBS0(31, res);
}

void eva_prog_31(void) {
    int sel = ND_INT(0, 3, 1);
    prog_31_impl(sel);
}
/* PROG-END id=31 */

/* ======================================================================== */
/* 32. Passing local address to callee (live across call)                   */
/* ======================================================================== */
/* PROG-BEGIN id=32 name=scope_addr_to_callee */
static void f32_add_to(int *dst, int v) {
    int tmp = *dst + v;
    *dst = tmp;
}

void eva_prog_32(void) {
    int x = 15;
    int y = 25;
    f32_add_to(&x, 5);
    f32_add_to(&y, x);
    OBS0(32, x);
    OBS1(32, y);
}
/* PROG-END id=32 */

/* ======================================================================== */
/* 33. Global pointer holding &local in scope, then cleared before exit     */
/* ======================================================================== */
/* PROG-BEGIN id=33 name=scope_global_ptr_cleared */
static int g33_safe = 777;
static int *g33_p = &g33_safe;

static int f33_read_gp(void) {
    return *g33_p;
}

void eva_prog_33(void) {
    int v_in_scope = 0;
    {
        int loc = 42;
        g33_p = &loc;
        v_in_scope = f33_read_gp();
        g33_p = &g33_safe;
    }
    int v_after = f33_read_gp();
    OBS0(33, v_in_scope);
    OBS1(33, v_after);
}
/* PROG-END id=33 */

/* ======================================================================== */
/* 34. Struct field holding &local in scope, overwritten before exit        */
/* ======================================================================== */
/* PROG-BEGIN id=34 name=scope_struct_ptr_field */
typedef struct {
    int *ptr;
    int tag;
} s34_holder_t;

static int g34_fallback = 900;

void eva_prog_34(void) {
    s34_holder_t h = { &g34_fallback, 1 };
    int v1 = 0;
    {
        int inner = 123;
        h.ptr = &inner;
        h.tag = 2;
        v1 = *h.ptr;
        h.ptr = &g34_fallback;
    }
    int v2 = *h.ptr;
    OBS0(34, v1);
    OBS1(34, v2);
    OBS2(34, h.tag);
}
/* PROG-END id=34 */

/* ======================================================================== */
/* 35. Direct recursion with outer-frame local preservation                 */
/* ======================================================================== */
/* PROG-BEGIN id=35 name=scope_direct_recursion */
static int f35_rec(int depth, int *caller_acc) {
    int frame_val = depth * 10;
    int *self_ptr = &frame_val;
    if (depth > 0) {
        int sub = f35_rec(depth - 1, self_ptr);
        *caller_acc += sub;
    }
    return *self_ptr;
}

void eva_prog_35(void) {
    int root_acc = 1;
    int top_ret = f35_rec(4, &root_acc);
    OBS0(35, top_ret);
    OBS1(35, root_acc);
}
/* PROG-END id=35 */

/* ======================================================================== */
/* 36. Mutual recursion with per-frame local pointers                       */
/* ======================================================================== */
/* PROG-BEGIN id=36 name=scope_mutual_recursion */
static int f36_odd(int n, int *out);

static int f36_even(int n, int *out) {
    int local_e = n * 2;
    if (n <= 0) {
        *out += 1;
        return local_e;
    }
    int r = f36_odd(n - 1, &local_e);
    *out += local_e;
    return r + local_e;
}

static int f36_odd(int n, int *out) {
    int local_o = n * 3;
    if (n <= 0) {
        *out += 2;
        return local_o;
    }
    int r = f36_even(n - 1, &local_o);
    *out += local_o;
    return r + local_o;
}

void eva_prog_36(void) {
    int sink = 0;
    int res = f36_even(4, &sink);
    OBS0(36, res);
    OBS1(36, sink);
}
/* PROG-END id=36 */

/* ======================================================================== */
/* 37. Array of pointers with nondet selection, local cleared before exit   */
/* ======================================================================== */
/* PROG-BEGIN id=37 name=scope_weak_write_array_ptrs */
static int g37_a = 100;
static int g37_b = 200;

static void prog_37_impl(int idx) {
    int *ptrs[3] = { &g37_a, &g37_b, &g37_a };
    int v_inner = 0;
    {
        int loc = 300;
        ptrs[2] = &loc;
        v_inner = *ptrs[idx];
        ptrs[2] = &g37_a;
    }
    int v_outer = *ptrs[idx];
    OBS0(37, v_inner);
    OBS1(37, v_outer);
}

void eva_prog_37(void) {
    int idx = ND_INT(0, 2, 2);
    prog_37_impl(idx);
}
/* PROG-END id=37 */

/* ======================================================================== */
/* 38. Branch-joined initialization + nondet table lookup                   */
/* ======================================================================== */
/* PROG-BEGIN id=38 name=scope_branch_join_init */
static const int g38_lut[4] = { 10, 25, 40, 55 };

static void prog_38_impl(int cond, int idx) {
    int x;
    if (cond) {
        x = g38_lut[idx] + 1;
    } else {
        x = g38_lut[idx] + 2;
    }
    OBS0(38, x);
}

void eva_prog_38(void) {
    int cond = ND_INT(0, 1, 1);
    int idx = ND_INT(0, 3, 2);
    prog_38_impl(cond, idx);
}
/* PROG-END id=38 */

#ifndef __FRAMAC__
int main(void) {
    eva_prog_1();
    eva_prog_2();
    eva_prog_3();
    eva_prog_4();
    eva_prog_5();
    eva_prog_6();
    eva_prog_7();
    eva_prog_8();
    eva_prog_9();
    for (int i = 0; i <= 7; i++) { prog_10_impl(i); }
    eva_prog_11();
    eva_prog_12();
    eva_prog_13();
    eva_prog_14();
    eva_prog_15();
    eva_prog_16();
    eva_prog_17();
    eva_prog_18();
    eva_prog_19();
    eva_prog_20();
    eva_prog_21();
    eva_prog_22();
    for (int k = 0; k <= 2; k++) { prog_23_impl(k); }
    eva_prog_24();
    eva_prog_25();
    for (int v = 1; v <= 5; v++) { prog_26_impl(v); }
    eva_prog_27();
    eva_prog_28();
    eva_prog_29();
    for (int k = 0; k <= 2; k++) { prog_30_impl(k); }
    for (int s = 0; s <= 3; s++) { prog_31_impl(s); }
    eva_prog_32();
    eva_prog_33();
    eva_prog_34();
    eva_prog_35();
    eva_prog_36();
    for (int i = 0; i <= 2; i++) { prog_37_impl(i); }
    for (int c = 0; c <= 1; c++) {
        for (int i = 0; i <= 3; i++) {
            prog_38_impl(c, i);
        }
    }
    printf("TOTAL %d\n", g_oracle_records);
    return 0;
}
#endif
