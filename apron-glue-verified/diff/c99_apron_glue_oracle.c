/* C99 oracle for ApronGlue_core (36 UB-free programs covering casts,
   unsigned/signed wraparound, unary negation, _Bool normalization, C99
   div/mod truncation toward zero, self-referential assignments, function
   calls, scopes, loops, volatile/bitfield/pointer/float/bitwise fallbacks,
   and relational guards). */
#include <stdio.h>
#include <stdint.h>
#include <stdbool.h>
#include <limits.h>

static int g_rec_count = 0;

static void rec(int pid, const char *tag, long long v) {
#ifndef FRAMA_C_ORACLE
  printf("R %d %s %lld\n", pid, tag, v);
#else
  (void)pid; (void)tag; (void)v;
#endif
  g_rec_count++;
}

static void rec_u(int pid, const char *tag, unsigned long long v) {
#ifndef FRAMA_C_ORACLE
  printf("R %d %s %llu\n", pid, tag, v);
#else
  (void)pid; (void)tag; (void)v;
#endif
  g_rec_count++;
}

/* Helpers for call-site coercion tests (DEF-APRON-02) */
static unsigned int helper_u32(unsigned int p) {
  return p;
}

static int helper_s32(int p) {
  return p + 1;
}

static unsigned char helper_u8(unsigned char p) {
  return (unsigned char)(p + 1u);
}

static long long helper_pair(unsigned int p, unsigned int q) {
  return (long long)p + (long long)q;
}

/* P01: DEF-APRON-01 unsigned add wraparound across widening cast */
static void p01_cast_u32_add_to_u64(void) {
  unsigned int a = 4294967295u;
  unsigned long long y = (unsigned long long)(a + 1u);
  unsigned long long z = (unsigned long long)(a + 5u);
  rec_u(1, "y", y);
  rec_u(1, "z", z);
}

/* P02: DEF-APRON-01b unsigned unary negation across widening cast */
static void p02_cast_u32_neg_to_s64(void) {
  unsigned int u = 1u;
  long long z = (long long)(-u);
  unsigned int u2 = 42u;
  long long z2 = (long long)(-u2);
  rec(2, "z", z);
  rec(2, "z2", z2);
}

/* P03: Unsigned subtraction wraparound across widening cast */
static void p03_cast_u32_sub_to_u64(void) {
  unsigned int a = 3u;
  unsigned int b = 5u;
  unsigned long long d = (unsigned long long)(a - b);
  rec_u(3, "d", d);
}

/* P04: Unsigned multiplication wraparound across widening cast */
static void p04_cast_u32_mul_to_u64(void) {
  unsigned int a = 65536u;
  unsigned int b = 65536u;
  unsigned long long m = (unsigned long long)(a * b);
  rec_u(4, "m", m);
}

/* P05: Narrowing casts signed -> unsigned and unsigned -> signed */
static void p05_narrowing_casts(void) {
  int x = 300;
  unsigned char uc = (unsigned char)x;
  signed char sc = (signed char)uc;
  unsigned int u = 0x12345678u;
  unsigned short us = (unsigned short)u;
  rec(5, "uc", (long long)uc);
  rec(5, "sc", (long long)sc);
  rec(5, "us", (long long)us);
}

/* P06: _Bool normalization (C99 6.3.1.2) */
static void p06_bool_normalization(void) {
  int a = 2;
  int b = 256;
  int c = 0;
  int d = -5;
  _Bool b1 = (_Bool)a;
  _Bool b2 = (_Bool)b;
  _Bool b3 = (_Bool)c;
  _Bool b4 = (_Bool)d;
  rec(6, "b1", (long long)b1);
  rec(6, "b2", (long long)b2);
  rec(6, "b3", (long long)b3);
  rec(6, "b4", (long long)b4);
}

/* P07: C99 integer division truncation toward zero (all 4 sign quadrants) */
static void p07_c99_div_quadrants(void) {
  int a1 = 7, b1 = 2;
  int a2 = -7, b2 = 2;
  int a3 = 7, b3 = -2;
  int a4 = -7, b4 = -2;
  rec(7, "q1", (long long)(a1 / b1));
  rec(7, "q2", (long long)(a2 / b2));
  rec(7, "q3", (long long)(a3 / b3));
  rec(7, "q4", (long long)(a4 / b4));
}

/* P08: C99 integer modulo (sign of dividend, all 4 quadrants) */
static void p08_c99_mod_quadrants(void) {
  int a1 = 7, b1 = 2;
  int a2 = -7, b2 = 2;
  int a3 = 7, b3 = -2;
  int a4 = -7, b4 = -2;
  rec(8, "r1", (long long)(a1 % b1));
  rec(8, "r2", (long long)(a2 % b2));
  rec(8, "r3", (long long)(a3 % b3));
  rec(8, "r4", (long long)(a4 % b4));
}

/* P09: DEF-APRON-02 start_call with wrapped unsigned arguments */
static void p09_call_wrapped_args(void) {
  unsigned int a = 4294967295u;
  unsigned int r1 = helper_u32(a + 1u);
  unsigned int u = 1u;
  unsigned int r2 = helper_u32(-u);
  long long r3 = helper_pair(a + 2u, -u);
  rec_u(9, "r1", r1);
  rec_u(9, "r2", r2);
  rec(9, "r3", r3);
}

/* P10: Call with narrowing implicit conversion to unsigned char */
static void p10_call_narrowing_arg(void) {
  unsigned int x = 255u;
  unsigned char r1 = helper_u8((unsigned char)(x + 1u));
  unsigned char r2 = helper_u8((unsigned char)300u);
  rec(10, "r1", (long long)r1);
  rec(10, "r2", (long long)r2);
}

/* P11: Self-referential assignments */
static void p11_self_assign(void) {
  int x = 10;
  x = x + 5;
  x = x * 2;
  x = x - 3;
  rec(11, "x", (long long)x);
}

/* P12: Conditional guards with ==, !=, <, <=, >, >= and ! */
static void p12_relational_guards(void) {
  int x = 5;
  int y = 10;
  int r = 0;
  if (x < y) r += 1;
  if (x <= 5) r += 2;
  if (!(x > y)) r += 4;
  if (!(x == y)) r += 8;
  if (y >= 10) r += 16;
  if (x != 6) r += 32;
  rec(12, "r", (long long)r);
}

/* P13: Double negation on guards !! */
static void p13_double_lnot_guard(void) {
  int x = 4;
  int r = 0;
  if (!!(x == 4)) r = 100;
  if (!(x != 4)) r += 23;
  rec(13, "r", (long long)r);
}

/* P14: Nested lexical scopes entering and leaving */
static void p14_nested_scopes(void) {
  int sum = 0;
  for (int i = 0; i < 4; i++) {
    int tmp = i * 3;
    sum = sum + tmp;
  }
  {
    int a = 7;
    sum = sum + a;
  }
  rec(14, "sum", (long long)sum);
}

/* P15: Pointer write aliasing a tracked scalar variable */
static void p15_pointer_aliasing(void) {
  int x = 1;
  int *p = &x;
  *p = 42;
  int y = x + 8;
  rec(15, "x", (long long)x);
  rec(15, "y", (long long)y);
}

/* P16: Partial byte overwrite of an int via unsigned char* */
static void p16_partial_overwrite(void) {
  unsigned int x = 0u;
  unsigned char *bp = (unsigned char *)&x;
  bp[0] = 0x11u;
  int nz = (x != 0u) ? 1 : 0;
  rec(16, "nz", (long long)nz);
}

/* P17: Volatile lvalue fallback */
static void p17_volatile_fallback(void) {
  volatile int v = 13;
  int x = v;
  int y = x + 1;
  rec(17, "x", (long long)x);
  rec(17, "y", (long long)y);
}

/* P18: Bitfield read/write fallback */
struct bf_s {
  unsigned int a : 5;
  int b : 4;
};
static void p18_bitfield_fallback(void) {
  struct bf_s s;
  s.a = 31u;
  s.b = -3;
  unsigned int ra = s.a;
  int rb = s.b;
  rec_u(18, "ra", ra);
  rec(18, "rb", (long long)rb);
}

/* P19: Bitwise and shift fallback */
static void p19_bitwise_shift(void) {
  unsigned int x = 0x5Au;
  unsigned int a = (x & 0x0Fu) + 1u;
  unsigned int b = (x | 0xA0u);
  unsigned int c = (x ^ 0xFFu);
  unsigned int d = (x << 2u);
  unsigned int e = (x >> 1u);
  rec_u(19, "a", a);
  rec_u(19, "b", b);
  rec_u(19, "c", c);
  rec_u(19, "d", d);
  rec_u(19, "e", e);
}

/* P20: Float-to-int cast fallback */
static void p20_float_to_int(void) {
  double d = 12.75;
  double dn = -3.9;
  int x = (int)d;
  int y = (int)dn;
  rec(20, "x", (long long)x);
  rec(20, "y", (long long)y);
}

/* P21: Simple bounded loop widening/narrowing */
static void p21_bounded_loop(void) {
  int s = 0;
  for (int i = 0; i < 10; i++) {
    s += i;
  }
  rec(21, "s", (long long)s);
}

/* P22: Branch join with different local paths */
static void p22_branch_join(void) {
  int acc = 0;
  for (int k = 0; k < 2; k++) {
    int y;
    if (k == 0) {
      int a = 10;
      y = a + 1;
    } else {
      int b = 20;
      y = b + 2;
    }
    acc += y;
  }
  rec(22, "acc", (long long)acc);
}

/* P23: Unsigned comparison after wraparound */
static void p23_unsigned_cmp_wrap(void) {
  unsigned int a = 4294967295u;
  int eq0 = ((a + 1u) == 0u) ? 1 : 0;
  int lt1 = ((a + 1u) < 1u) ? 1 : 0;
  rec(23, "eq0", (long long)eq0);
  rec(23, "lt1", (long long)lt1);
}

/* P24: Unsigned wraparound inside division operand */
static void p24_div_after_wrap(void) {
  unsigned int a = 4294967295u;
  unsigned int q = (a + 1u) / 2u;
  unsigned long long q2 = ((unsigned long long)(a + 1u)) / 2ULL;
  rec_u(24, "q", q);
  rec_u(24, "q2", q2);
}

/* P25: Unsigned wraparound inside modulo operand */
static void p25_mod_after_wrap(void) {
  unsigned int a = 4294967295u;
  unsigned int r = (a + 7u) % 5u;
  unsigned long long r2 = ((unsigned long long)(a + 7u)) % 5ULL;
  rec_u(25, "r", r);
  rec_u(25, "r2", r2);
}

/* P26: Chained widening + narrowing casts */
static void p26_chained_casts(void) {
  unsigned int a = 4294967295u;
  long long s = (long long)(unsigned long long)(a + 1u);
  unsigned int back = (unsigned int)(s + 3LL);
  rec(26, "s", s);
  rec_u(26, "back", back);
}

/* P27: 64-bit large integer constants (exceeding 63-bit OCaml int) */
static void p27_large_64bit_constants(void) {
  unsigned long long big = 10000000000000000000ULL;
  unsigned long long diff = big - 9999999999999999900ULL;
  rec_u(27, "diff", diff);
}

/* P28: Signed negative zero / negation of zero */
static void p28_neg_zero(void) {
  int x = 0;
  int nx = -x;
  unsigned int u = 0u;
  unsigned long long nu = (unsigned long long)(-u);
  rec(28, "nx", (long long)nx);
  rec_u(28, "nu", nu);
}

/* P29: Struct copy affecting scalar extraction */
struct pair_s { int a; int b; };
static void p29_struct_copy(void) {
  struct pair_s p1 = { 3, 4 };
  struct pair_s p2 = p1;
  int sum = p2.a + p2.b;
  rec(29, "sum", (long long)sum);
}

/* P30: Array element writes with constant and variable index */
static void p30_array_access(void) {
  int arr[4] = { 1, 2, 3, 4 };
  int i = 2;
  arr[i] = 10;
  int s = arr[0] + arr[2] + arr[3];
  rec(30, "s", (long long)s);
}

/* P31: Enum arithmetic and cast */
enum color_e { C_RED = 0, C_GREEN = 5, C_BLUE = 10 };
static void p31_enum_arith(void) {
  enum color_e c = C_GREEN;
  int x = (int)c + (int)C_BLUE;
  rec(31, "x", (long long)x);
}

/* P32: Multiple sequential calls to same helper (MemExec reuse) */
static void p32_memexec_calls(void) {
  int r1 = helper_s32(5);
  int r2 = helper_s32(5);
  int r3 = helper_s32(10);
  rec(32, "r1", (long long)r1);
  rec(32, "r2", (long long)r2);
  rec(32, "r3", (long long)r3);
}

/* P33: Even/odd branch narrowing (related to DEF-APRON-04) */
static void p33_even_odd_branch(void) {
  int x = 0;
  int hit = 0;
  for (int i = 0; i < 2; i++) {
    x = i * 2;
    if (x == 1) {
      hit = 1;
    }
  }
  rec(33, "hit", (long long)hit);
}

/* P34: Signed char promotion and wraparound */
static void p34_char_promotion(void) {
  unsigned char a = 200u;
  unsigned char b = 100u;
  int sum_int = (int)a + (int)b;
  unsigned char sum_u8 = (unsigned char)(a + b);
  rec(34, "sum_int", (long long)sum_int);
  rec(34, "sum_u8", (long long)sum_u8);
}

/* P35: Pointer address expression fallback */
static void p35_addr_of(void) {
  int x = 9;
  int *p = &x;
  int eq = (p == &x) ? 1 : 0;
  rec(35, "eq", (long long)eq);
}

/* P36: Complex expression combining neg, wrap, cast, div, guard */
static void p36_combined_pipeline(void) {
  unsigned int a = 4294967294u;
  unsigned int b = a + 3u; /* 1u */
  long long w = (long long)(-b); /* 4294967295LL */
  long long q = (w - 4294967288LL) / 2LL; /* 7 / 2 = 3 */
  int ok = (q == 3LL) ? 1 : 0;
  rec_u(36, "b", b);
  rec(36, "w", w);
  rec(36, "q", q);
  rec(36, "ok", (long long)ok);
}

int main(void) {
  p01_cast_u32_add_to_u64();
  p02_cast_u32_neg_to_s64();
  p03_cast_u32_sub_to_u64();
  p04_cast_u32_mul_to_u64();
  p05_narrowing_casts();
  p06_bool_normalization();
  p07_c99_div_quadrants();
  p08_c99_mod_quadrants();
  p09_call_wrapped_args();
  p10_call_narrowing_arg();
  p11_self_assign();
  p12_relational_guards();
  p13_double_lnot_guard();
  p14_nested_scopes();
  p15_pointer_aliasing();
  p16_partial_overwrite();
  p17_volatile_fallback();
  p18_bitfield_fallback();
  p19_bitwise_shift();
  p20_float_to_int();
  p21_bounded_loop();
  p22_branch_join();
  p23_unsigned_cmp_wrap();
  p24_div_after_wrap();
  p25_mod_after_wrap();
  p26_chained_casts();
  p27_large_64bit_constants();
  p28_neg_zero();
  p29_struct_copy();
  p30_array_access();
  p31_enum_arith();
  p32_memexec_calls();
  p33_even_odd_branch();
  p34_char_promotion();
  p35_addr_of();
  p36_combined_pipeline();
#ifndef FRAMA_C_ORACLE
  printf("TOTAL %d\n", g_rec_count);
#endif
  return 0;
}
