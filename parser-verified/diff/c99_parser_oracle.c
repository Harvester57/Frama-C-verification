/* Part A ground truth for Parser_core: UB-free C99 facts the model
 * relies on, one fact per line (replayed by diff_probe_extracted.ml).
 *   INT lex val sz uns         : C99 6.4.4.1 dec/oct/hex integer literals + suffixes
 *   FLOAT_DEC tag sz bits      : C99 6.4.4.2 decimal float literals (IEEE-754 hex bits)
 *   FLOAT_HEX tag sz bits      : C99 6.4.4.2 hex float literals (IEEE-754 hex bits)
 *   ESC_CHAR tag val           : C99 6.4.4.4 char escapes (\x, octal, \0, \\, etc.)
 *   ESC_STR tag len b0 ...     : C99 6.4.5 string escape bytes
 *   WIDE_CHAR tag val          : C99 6.4.4.4 wide char literals (L'\x41', L'\x1234', UCN)
 *   WIDE_STR tag len c0 ...    : C99 6.4.5 wide string code units (L"e", L"\u00e9")
 *   EXPR tag val               : C99 6.5 precedence & associativity (all binary/unary/ternary)
 *   PROMO kind bare plus tint  : C99 6.5.3.3p1 unary '+' integer promotion sizeof(+c)
 *   PARAM_6753P11 val          : ISO C99 6.7.5.3p11 int (T) -> int (*)(T) disambiguation
 *   SHADOW tag val             : C99 6.2.1 typedef shadowing (block/for/enum/struct)
 *   DESIG_INIT tag v0 ...      : C99 6.7.8 nested designated initializers
 *
 * Compiled 4 ways (gcc/clang x -O0/-O2, -std=c99 -Wall -Wextra -Werror) plus
 * gcc ASan+UBSan (-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all);
 * all 5 outputs must be byte-identical with zero warnings and zero sanitizer errors.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static void print_f32(const char *kind, const char *tag, float f) {
  uint32_t u = 0;
  memcpy(&u, &f, sizeof u);
  printf("%s %s %u %08x\n", kind, tag, (unsigned)sizeof f, (unsigned)u);
}

static void print_f64(const char *kind, const char *tag, double d) {
  uint64_t u = 0;
  memcpy(&u, &d, sizeof u);
  printf("%s %s %u %016llx\n", kind, tag, (unsigned)sizeof d, (unsigned long long)u);
}

/* ISO C99 6.7.5.3p11: in a parameter declaration, if an identifier can be
 * treated either as a typedef name or as a parameter name, it shall be taken
 * as a typedef name. Thus `int (T)` is an unnamed function parameter `int (*)(T)`. */
typedef int T;

static int add_one(int x) { return x + 1; }
static int mul_two(int x) { return x * 2; }

static int c99_param_fn(int (T), int (T));
static int c99_param_fn(int (*a)(int), int (*b)(int)) {
  return a(10) + b(20);
}

static int test_shadow_block(void) {
  int T = 2;
  {
    typedef int T;
    T a = 1;
    (void)a;
  }
  {
    int x = 10;
    /* Outer `int T = 2` must be restored; `(T) - x` is subtraction `2 - 10 = -8`,
     * NOT a cast `(T)(-x)`. */
    int y = (T) - x;
    return y;
  }
}

static int test_shadow_for_init(void) {
  int acc = 0;
  for (int T = 0; T < 3; T++) {
    acc += T;
  }
  /* Outer `typedef int T` must be restored after the `for` scope exits. */
  T x = 42 + acc;
  return x;
}

static int test_shadow_enum(void) {
  enum { T = 42 };
  return T;
}

struct shadow_s {
  int T;
};

static int test_shadow_struct(void) {
  struct shadow_s s;
  s.T = 77;
  return s.T;
}

static int test_shadow_nested_var(void) {
  int T = 5;
  int r = T;
  {
    int T = 12;
    r += T;
  }
  r += T;
  return r;
}

struct desig_inner {
  int v;
  int m[2];
};

struct desig_outer {
  struct desig_inner n;
  int a[2][2];
};

int main(void) {
  /* 1. C99 integer literals: dec / oct / hex + suffixes */
  printf("INT 0 %lld %u %d\n", (long long)(0), (unsigned)sizeof(0), 0);
  printf("INT 42 %lld %u %d\n", (long long)(42), (unsigned)sizeof(42), 0);
  printf("INT 077 %lld %u %d\n", (long long)(077), (unsigned)sizeof(077), 0);
  printf("INT 0123 %lld %u %d\n", (long long)(0123), (unsigned)sizeof(0123), 0);
  printf("INT 0x1a %lld %u %d\n", (long long)(0x1a), (unsigned)sizeof(0x1a), 0);
  printf("INT 0XFF %lld %u %d\n", (long long)(0XFF), (unsigned)sizeof(0XFF), 0);
  printf("INT 0x1aU %llu %u %d\n", (unsigned long long)(0x1aU), (unsigned)sizeof(0x1aU), 1);
  printf("INT 42L %lld %u %d\n", (long long)(42L), (unsigned)sizeof(42L), 0);
  printf("INT 42UL %llu %u %d\n", (unsigned long long)(42UL), (unsigned)sizeof(42UL), 1);
  printf("INT 42LL %lld %u %d\n", (long long)(42LL), (unsigned)sizeof(42LL), 0);
  printf("INT 42ULL %llu %u %d\n", (unsigned long long)(42ULL), (unsigned)sizeof(42ULL), 1);
  printf("INT 0x7fffffff %lld %u %d\n", (long long)(0x7fffffff), (unsigned)sizeof(0x7fffffff), 0);
  printf("INT 0x80000000U %llu %u %d\n", (unsigned long long)(0x80000000U), (unsigned)sizeof(0x80000000U), 1);
  printf("INT 0xffffffffULL %llu %u %d\n", (unsigned long long)(0xffffffffULL), (unsigned)sizeof(0xffffffffULL), 1);

  /* 2. C99 decimal & hexadecimal float literals */
  print_f64("FLOAT_DEC", "1.0", 1.0);
  print_f64("FLOAT_DEC", "1.", 1.);
  print_f64("FLOAT_DEC", ".5e-1", .5e-1);
  print_f64("FLOAT_DEC", "1e-1", 1e-1);
  print_f64("FLOAT_DEC", "125e-3", 125e-3);
  print_f32("FLOAT_DEC", "1.5f", 1.5f);
  print_f32("FLOAT_DEC", "0.25f", 0.25f);
  print_f64("FLOAT_HEX", "0x1.fp+2", 0x1.fp+2);
  print_f64("FLOAT_HEX", "0x1.8p-1", 0x1.8p-1);
  print_f64("FLOAT_HEX", "0x1p0", 0x1p0);
  print_f64("FLOAT_HEX", "0x0.8p0", 0x0.8p0);
  print_f32("FLOAT_HEX", "0x1.4p+3f", 0x1.4p+3f);

  /* 3. C99 char & string escapes (\x, octal, \0, \\, simple escapes) */
  printf("ESC_CHAR x41 %d\n", (int)(unsigned char)'\x41');
  printf("ESC_CHAR x041 %d\n", (int)(unsigned char)'\x041');
  printf("ESC_CHAR x010 %d\n", (int)(unsigned char)'\x010');
  printf("ESC_CHAR xff %d\n", (int)(unsigned char)'\xff');
  printf("ESC_CHAR oct0 %d\n", (int)(unsigned char)'\0');
  printf("ESC_CHAR oct77 %d\n", (int)(unsigned char)'\77');
  printf("ESC_CHAR oct101 %d\n", (int)(unsigned char)'\101');
  printf("ESC_CHAR oct377 %d\n", (int)(unsigned char)'\377');
  printf("ESC_CHAR bslash %d\n", (int)(unsigned char)'\\');
  printf("ESC_CHAR squote %d\n", (int)(unsigned char)'\'');
  printf("ESC_CHAR dquote %d\n", (int)(unsigned char)'\"');
  printf("ESC_CHAR nl %d\n", (int)(unsigned char)'\n');
  printf("ESC_CHAR tab %d\n", (int)(unsigned char)'\t');
  printf("ESC_CHAR cr %d\n", (int)(unsigned char)'\r');
  printf("ESC_CHAR vtab %d\n", (int)(unsigned char)'\v');
  printf("ESC_CHAR bel %d\n", (int)(unsigned char)'\a');
  printf("ESC_CHAR bs %d\n", (int)(unsigned char)'\b');
  printf("ESC_CHAR ff %d\n", (int)(unsigned char)'\f');
  printf("ESC_CHAR qmark %d\n", (int)(unsigned char)'\?');

  {
    static const char s_x041[] = "\x041";
    static const char s_nul[] = "a\0b";
    static const char s_bs[] = "\\\"'\n";
    static const char s_oct[] = "\101\060";
    printf("ESC_STR x041 %u %d\n",
           (unsigned)(sizeof s_x041 - 1),
           (int)(unsigned char)s_x041[0]);
    printf("ESC_STR a_nul_b %u %d %d %d\n",
           (unsigned)(sizeof s_nul - 1),
           (int)(unsigned char)s_nul[0],
           (int)(unsigned char)s_nul[1],
           (int)(unsigned char)s_nul[2]);
    printf("ESC_STR bs_quotes_nl %u %d %d %d %d\n",
           (unsigned)(sizeof s_bs - 1),
           (int)(unsigned char)s_bs[0],
           (int)(unsigned char)s_bs[1],
           (int)(unsigned char)s_bs[2],
           (int)(unsigned char)s_bs[3]);
    printf("ESC_STR oct_A0 %u %d %d\n",
           (unsigned)(sizeof s_oct - 1),
           (int)(unsigned char)s_oct[0],
           (int)(unsigned char)s_oct[1]);
  }

  /* 4. C99 wide char & wide string literals */
  {
    static const wchar_t ws_e[] = L"e";
    static const wchar_t ws_eacute[] = L"\u00e9";
    static const wchar_t ws_mix[] = "a" L"b" "c";
    printf("WIDE_CHAR x41 %lld\n", (long long)L'\x41');
    printf("WIDE_CHAR x1234 %lld\n", (long long)L'\x1234');
    printf("WIDE_CHAR x0100 %lld\n", (long long)L'\x0100');
    printf("WIDE_CHAR u00e9 %lld\n", (long long)L'\u00e9');
    printf("WIDE_STR e %u %lld\n",
           (unsigned)(sizeof ws_e / sizeof ws_e[0] - 1),
           (long long)ws_e[0]);
    printf("WIDE_STR u00e9 %u %lld\n",
           (unsigned)(sizeof ws_eacute / sizeof ws_eacute[0] - 1),
           (long long)ws_eacute[0]);
    printf("WIDE_STR mix_abc %u %lld %lld %lld\n",
           (unsigned)(sizeof ws_mix / sizeof ws_mix[0] - 1),
           (long long)ws_mix[0],
           (long long)ws_mix[1],
           (long long)ws_mix[2]);
  }

  /* 5. C99 expression precedence & associativity (all levels, strictly UB-free).
   * Suppress only -Wparentheses / -Wlogical-not-parentheses in this block so
   * GCC and Clang actually parse the unparenthesized C99 precedence grammar. */
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wparentheses"
#pragma GCC diagnostic ignored "-Wlogical-not-parentheses"
  {
    volatile int v1 = 1, v2 = 2, v3 = 3, v4 = 4, v5 = 5, v6 = 6, v7 = 7, v10 = 10;
    volatile int vm7 = -7;
    volatile unsigned u1 = 1u, u2 = 2u, u3 = 3u, u6 = 6u, u12 = 12u;
    int a = v1, b = v2, c = v3, d = v4, e = v5, f = v6, g = v7, ten = v10;
    int m7 = vm7;
    unsigned ua = u1, ub = u2, uc = u3, uf = u6, u12v = u12;

    printf("EXPR mul_over_add %d\n", b + c * d);
    printf("EXPR add_paren_mul %d\n", (b + c) * d);
    printf("EXPR sub_left_assoc %d\n", ten - d - c);
    printf("EXPR div_left_assoc %d\n", (ten * c) / e / b);
    printf("EXPR mod_over_sub %d\n", ten - g % c);
    printf("EXPR div_trunc_neg %d\n", m7 / b);
    printf("EXPR rem_trunc_neg %d\n", m7 % b);
    printf("EXPR shift_add_prec %u\n", ua << (ub + uc));
    printf("EXPR add_over_shift %u\n", ua + ub << uc);
    printf("EXPR rshift_left_assoc %u\n", u12v >> ua >> ua);
    printf("EXPR shift_over_rel %d\n", (int)(ua << ub < uf));
    printf("EXPR rel_left_assoc %d\n", (int)(a < b < c));
    printf("EXPR rel_over_eq %d\n", (int)(a == b < c));
    printf("EXPR eq_left_assoc %d\n", (int)(a == b == 0));
    printf("EXPR ne_over_bitand %u\n", (unsigned)(f & d != e));
    printf("EXPR bitand_over_bitxor %u\n", uc ^ ub & ua);
    printf("EXPR bitxor_over_bitor %u\n", ua | uc ^ ub);
    printf("EXPR bitand_over_bitor %u\n", ua | ub & uc);
    printf("EXPR land_over_lor %d\n", (int)(a || 0 && 0));
    printf("EXPR lor_over_ternary %d\n", 0 || a ? b : c);
    printf("EXPR ternary_right_assoc %d\n", 0 ? a : 0 ? b : c);
    printf("EXPR ternary_right_assoc2 %d\n", a ? b : c ? d : e);
    printf("EXPR unary_minus_mul %d\n", -b * c);
    printf("EXPR unary_not_eq %d\n", (int)(!0 == 1));
    printf("EXPR unary_bnot_mask %u\n", ~0u & 0xffu);
    printf("EXPR unary_plus_val %d\n", +(-e));
    printf("EXPR sizeof_sub %u\n", (unsigned)(sizeof(int) - 1));
  }
#pragma GCC diagnostic pop

  /* 6. Unary '+' integer promotion (ISO C99 6.5.3.3p1) */
  {
    char c = 0;
    signed char sc = 0;
    unsigned char uc = 0;
    short s = 0;
    unsigned short us = 0;
    printf("PROMO char %u %u %u\n",
           (unsigned)sizeof(c), (unsigned)sizeof(+c), (unsigned)sizeof(int));
    printf("PROMO schar %u %u %u\n",
           (unsigned)sizeof(sc), (unsigned)sizeof(+sc), (unsigned)sizeof(int));
    printf("PROMO uchar %u %u %u\n",
           (unsigned)sizeof(uc), (unsigned)sizeof(+uc), (unsigned)sizeof(int));
    printf("PROMO short %u %u %u\n",
           (unsigned)sizeof(s), (unsigned)sizeof(+s), (unsigned)sizeof(int));
    printf("PROMO ushort %u %u %u\n",
           (unsigned)sizeof(us), (unsigned)sizeof(+us), (unsigned)sizeof(int));
  }

  /* 7. ISO C99 6.7.5.3p11 parameter disambiguation */
  printf("PARAM_6753P11 %d\n", c99_param_fn(add_one, mul_two));

  /* 8. Typedef shadowing across inner blocks / for-init / enums / structs */
  printf("SHADOW block_typedef_restore %d\n", test_shadow_block());
  printf("SHADOW for_init_restore %d\n", test_shadow_for_init());
  printf("SHADOW enum_shadow %d\n", test_shadow_enum());
  printf("SHADOW struct_member_shadow %d\n", test_shadow_struct());
  printf("SHADOW inner_var_shadow %d\n", test_shadow_nested_var());

  /* 9. Nested designated initializers (ISO C99 6.7.8) */
  {
    struct desig_outer o = {
      .n.v = 7,
      .n.m[1] = 6,
      .a[1][1] = 5,
      .a[0][1] = 9,
      .n.m[0] = 4
    };
    printf("DESIG_INIT nested %d %d %d %d %d %d %d\n",
           o.n.v, o.n.m[0], o.n.m[1],
           o.a[0][0], o.a[0][1], o.a[1][0], o.a[1][1]);
  }

  return 0;
}
