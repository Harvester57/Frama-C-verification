/* C99 oracle for EvalTransfer_core (Part A of run_diff.sh).
 *
 * Prints one fact per line, as space-separated tokens, for the concrete
 * semantics the model of eval-transfer-verified/rocq/ValuationTypes.v and
 * TransferStmt.v covers: integer conversions (wrap), arithmetic and
 * division, comparisons, logical negation, bitfield stores, switch case
 * conversion, and struct copies.  Built with gcc and clang at -O0 and -O2
 * and with ASan/UBSan; the four outputs must be byte-identical.  Part E
 * replays every line on the extracted OCaml model.
 *
 * Conversions to signed narrow types and to signed bitfields are
 * implementation-defined (C99 6.3.1.3p3); gcc and clang reduce modulo 2^N,
 * which is the choice of ValuationTypes.wrap. */
#include <stdio.h>
#include <string.h>

struct bits {
  unsigned u3 : 3;
  int b3 : 3;
  unsigned u5 : 5;
};

struct quad {
  int a, b, c, d;
};

static const long long conv_inputs[] = {
  -1, 0, 1, 127, 128, 255, 256, 257, -128, -129, 32767, 32768, 65535, 65536,
  2147483647LL, 2147483648LL, 4294967295LL, 4294967296LL, -2147483648LL, -2147483649LL
};

static const int div_inputs[][2] = {
  {7, 2}, {-7, 2}, {7, -2}, {-7, -2}, {100, 3}, {-100, 7}, {2147483647, -1},
  {-2147483647, 2}, {0, 5}, {5, 7}, {-5, 7}, {1000000, -3}
};

static const int cmp_inputs[][2] = {
  {0, 0}, {1, 2}, {2, 1}, {-1, 1}, {-5, -5}, {2147483647, -2147483647}
};

static const char *switch_u32(unsigned u) {
  switch (u) {
  case -1: return "case_m1";
  case 0: return "case_0";
  case 4294967294u: return "case_m2";
  default: return "default";
  }
}

static const char *switch_s8(signed char c) {
  switch (c) {
  case 255: return "case_255";
  case -1: return "case_m1";
  case 127: return "case_127";
  default: return "default";
  }
}

static const char *switch_ll(long long v) {
  switch (v) {
  case 4294967296LL: return "case_2p32";
  case 0: return "case_0";
  case -1: return "case_m1";
  default: return "default";
  }
}

int main(void) {
  size_t i;
  int x;

  for (i = 0; i < sizeof conv_inputs / sizeof conv_inputs[0]; i++) {
    long long v = conv_inputs[i];
    printf("wrap 8 0 %lld %u\n", v, (unsigned)(unsigned char)v);
    printf("wrap 8 1 %lld %d\n", v, (int)(signed char)v);
    printf("wrap 16 0 %lld %u\n", v, (unsigned)(unsigned short)v);
    printf("wrap 16 1 %lld %d\n", v, (int)(short)v);
    printf("wrap 32 0 %lld %u\n", v, (unsigned)v);
    printf("wrap 32 1 %lld %d\n", v, (int)v);
  }

  for (i = 0; i < sizeof div_inputs / sizeof div_inputs[0]; i++) {
    int a = div_inputs[i][0], b = div_inputs[i][1];
    printf("div %d %d %d %d\n", a, b, a / b, a % b);
  }

  for (i = 0; i < sizeof cmp_inputs / sizeof cmp_inputs[0]; i++) {
    int a = cmp_inputs[i][0], b = cmp_inputs[i][1];
    printf("cmp %d %d %d %d %d %d %d %d\n", a, b, a < b, a <= b, a > b, a >= b, a == b, a != b);
    printf("lnot %d %d\n", a, !a);
  }

  for (x = -20; x <= 40; x++) {
    struct bits s;
    memset(&s, 0, sizeof s);
    s.u3 = x;
    s.b3 = x;
    s.u5 = x;
    printf("bitfield %d %u %d %u\n", x, (unsigned)s.u3, (int)s.b3, (unsigned)s.u5);
  }

  printf("switch_u32 4294967295 %s\n", switch_u32(4294967295u));
  printf("switch_u32 4294967294 %s\n", switch_u32(4294967294u));
  printf("switch_u32 0 %s\n", switch_u32(0u));
  printf("switch_s8 -1 %s\n", switch_s8((signed char)-1));
  printf("switch_s8 127 %s\n", switch_s8((signed char)127));
  printf("switch_ll 4294967296 %s\n", switch_ll(4294967296LL));
  printf("switch_ll -1 %s\n", switch_ll(-1LL));

  {
    struct quad q = {1, 2, 3, 4}, r;
    q = q; /* exact self-copy: allowed, identity */
    r = q; /* copy: snapshot of the source */
    printf("copy %d %d %d %d %d %d %d %d\n", q.a, q.b, q.c, q.d, r.a, r.b, r.c, r.d);
  }
  return 0;
}
