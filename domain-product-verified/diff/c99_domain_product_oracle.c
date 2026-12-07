/* C99 oracle for the DomainProduct_core differential suite.
 *
 * Every program prog_N exercises the multi-domain product, the per-function
 * domain modes (shared helpers h_* are the targets of
 * -eva-domains-function), memexec (repeated identical calls), recursion,
 * pointers, arrays of structures and bitwise operators, and records its
 * observable results with rec(id, value).
 *
 * Built natively, rec prints "id value" lines (4-way gcc/clang -O0/-O2
 * plus ASan/UBSan must agree).  Under Frama-C (__FRAMAC__), rec becomes
 * Frama_C_show_each_rec(id, value) and run_diff checks that every concrete
 * value is inside the abstract value Eva reports for that id.
 */
#ifdef __FRAMAC__
#include "__fc_builtin.h"
#define rec(id, v) Frama_C_show_each_rec((id), (v))
#else
#include <stdio.h>
static void rec(int id, int v) { printf("%d %d\n", id, v); }
#endif

int G1, G2, G3;
int garr[8];
unsigned gu;

struct pt { int x; int y; unsigned char tag; };
struct pt pts[4];

/* ------------------------------------------------------------------ */
/* Shared helpers: targets of -eva-domains-function                     */
/* ------------------------------------------------------------------ */

int h_copy(int v) { G1 = v; return G1; }

void h_mut(int *p, int d) { *p = *p + d; G2 = G2 + 1; }

int h_rec(int n, int *acc) {
  int loc = n;
  if (n <= 0) { *acc = *acc + 1; return 0; }
  int r = h_rec(n - 1, acc);
  return r + loc;
}

int h_loop(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) { s += i; garr[i & 7] = s; }
  return s;
}

int h_ptr(int *t, int i, int v) { t[i] = v; return t[(i + 1) & 7]; }

unsigned h_bits(unsigned x) { return ((x << 3) & 0xF0u) | (x >> 5); }

void h_pts(int k, int v) { pts[k & 3].x = v; pts[k & 3].y = v + 1; pts[k & 3].tag = (unsigned char)(v ^ 0x5A); }

int h_twice(int v) { return h_copy(v) + h_copy(v + 1); }

int (*h_fp)(int) = h_copy;

/* ------------------------------------------------------------------ */
/* Programs                                                             */
/* ------------------------------------------------------------------ */

void prog_0(void) { int x = 7; int y = x; int r = h_copy(x); rec(0, r); rec(1, x - y); rec(2, G1); }
void prog_1(void) { int a = 3; h_mut(&a, 4); rec(3, a); rec(4, G2); }
void prog_2(void) { int acc = 0; int r = h_rec(3, &acc); rec(5, r); rec(6, acc); }
void prog_3(void) { int s = h_loop(6); rec(7, s); rec(8, garr[5]); }
void prog_4(void) { int t[8] = {1, 2, 3, 4, 5, 6, 7, 8}; int r = h_ptr(t, 2, 40); rec(9, r); rec(10, t[2]); }
void prog_5(void) { unsigned u = h_bits(0x37u); rec(11, (int)u); gu = u ^ 0x0Fu; rec(12, (int)gu); }
void prog_6(void) { h_pts(1, 9); rec(13, pts[1].x); rec(14, pts[1].y); rec(15, pts[1].tag); }
void prog_7(void) { int r1 = h_copy(5); int r2 = h_copy(5); rec(16, r1 + r2); rec(17, G1); }
void prog_8(void) { int x = 2; int y = x + 3; h_mut(&x, 10); rec(18, y - x); rec(19, x); }
void prog_9(void) { int r = h_twice(4); rec(20, r); rec(21, G1); }
void prog_10(void) { int r = h_fp(11); rec(22, r); h_fp = h_twice; r = h_fp(1); rec(23, r); h_fp = h_copy; }
void prog_11(void) {
  int acc = 5; int r = 0;
  for (int i = 0; i < 3; i++) r += h_rec(i, &acc);
  rec(24, r); rec(25, acc);
}
void prog_12(void) {
  int t[8] = {0};
  for (int i = 0; i < 8; i++) h_ptr(t, i, i * i);
  rec(26, t[3]); rec(27, t[7]);
}
void prog_13(void) {
  unsigned acc = 1u;
  for (int i = 0; i < 4; i++) acc = h_bits(acc + (unsigned)i);
  rec(28, (int)acc);
}
void prog_14(void) {
  for (int k = 0; k < 4; k++) h_pts(k, k * 3);
  int s = 0;
  for (int k = 0; k < 4; k++) s += pts[k].x + pts[k].y;
  rec(29, s); rec(30, pts[2].tag);
}
void prog_15(void) {
  int x = 4; int *p = &x; int y = *p;
  h_mut(p, -1);
  rec(31, x); rec(32, y); rec(33, x - y);
}
void prog_16(void) { G3 = 9; int a = G3; int r = h_copy(a); rec(34, r - G3); rec(35, G1 == G3); }
void prog_17(void) {
  int acc = 0;
  int r = h_rec(5, &acc);
  int s = h_loop(r & 7);
  rec(36, r); rec(37, s); rec(38, acc);
}
void prog_18(void) {
  int t[8] = {9, 9, 9, 9, 9, 9, 9, 9};
  int i = 4;
  int before = t[i];
  int r = h_ptr(t, i, before - 9);
  rec(39, r); rec(40, t[i]); rec(41, before);
}
void prog_19(void) {
  int x = 1;
  for (int i = 0; i < 5; i++) { if (i & 1) h_mut(&x, i); else x = x * 2; }
  rec(42, x); rec(43, G2);
}
void prog_20(void) {
  unsigned v = 0xA5u;
  unsigned w = h_bits(v) & h_bits(v >> 1);
  rec(44, (int)w); rec(45, (int)(w >> 2));
}
void prog_21(void) {
  int a = h_copy(1), b = h_copy(2), c = h_copy(3);
  rec(46, a + b + c); rec(47, G1);
}
void prog_22(void) {
  int acc = 0;
  int r1 = h_rec(2, &acc);
  int r2 = h_rec(2, &acc);
  rec(48, r1 - r2); rec(49, acc);
}
void prog_23(void) {
  h_pts(3, 100);
  struct pt q = pts[3];
  q.x = q.x - q.y;
  rec(50, q.x); rec(51, q.tag);
}

#ifndef NO_ORACLE_MAIN
/* Programs without recursion (gauges aborts on recursive calls). */
int main_norec(void)
{
  prog_0(); prog_1(); prog_3(); prog_4(); prog_5(); prog_6(); prog_7();
  prog_8(); prog_9(); prog_10(); prog_12(); prog_13(); prog_14(); prog_15();
  prog_16(); prog_18(); prog_19(); prog_20(); prog_21(); prog_23();
  return 0;
}

int main_full(void)
{
  prog_0(); prog_1(); prog_2(); prog_3(); prog_4(); prog_5(); prog_6(); prog_7();
  prog_8(); prog_9(); prog_10(); prog_11(); prog_12(); prog_13(); prog_14(); prog_15();
  prog_16(); prog_17(); prog_18(); prog_19(); prog_20(); prog_21(); prog_22(); prog_23();
  return 0;
}

#ifdef ORACLE_NOREC
int main(void) { return main_norec(); }
#else
int main(void) { return main_full(); }
#endif
#endif
