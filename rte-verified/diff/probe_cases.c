/* Part D probe cases: each function assigns its local r once; the live
   probe (diff_probe_upstream.ml) runs RteGen.Visit.iter_stmt on that
   statement and the extracted harness (diff_probe_extracted.ml) runs the
   model on the same statement. Parsed with -machdep gcc_x86_64. */
typedef int myint;
enum E { EA, EB };
struct Z { int n; int a[0]; };

int pc_f2i_typedef(double d) { myint r; r = (myint)d; return r; }
int pc_f2i_enum(double d) { enum E r; r = (enum E)d; return (int)r; }
int pc_f2i_int(double d) { int r; r = (int)d; return r; }
int pc_f2i_uint(double d) { unsigned r; r = (unsigned)d; return (int)r; }
int pc_f2i_real(float a) { int r; r = (int)(a + 64.0f); return r; }
int pc_shift_max(void) { int r; r = 2147483647 << 0; return r; }
int pc_shift_umax(void) { unsigned r; r = 4294967295U << 0; return (int)r; }
int pc_shift_ok(void) { int r; r = 1 << 3; return r; }
int pc_shift_var(int x, int y) { int r; r = x << y; return r; }
int pc_div(int x, int y) { int r; r = x / y; return r; }
int pc_mod_const(int x) { int r; r = x % 7; return r; }
int pc_add(int x, int y) { int r; r = x + y; return r; }
int pc_neg(int x) { int r; r = -x; return r; }
int pc_zero_len(int i) { int a[0]; int r; r = a[i]; return r; }
int pc_zero_len_ptr(struct Z *p, int i) { int r; r = p->a[i]; return r; }
int pc_index(int i) { int a[4]; int r; r = a[i]; return r; }
int pc_deref(int *p) { int r; r = *p; return r; }
long long pc_shift_huge(void) { long long r; r = 1LL << 0x7fffffffffffffffLL; return r; }
long long pc_shift_large(void) { long long r; r = 1LL << 64LL; return r; }
