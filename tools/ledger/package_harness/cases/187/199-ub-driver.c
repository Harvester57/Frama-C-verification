/* GH #199 driver (package 187, case ub).
   The source text of each f_* is the package's.  One operation runs per
   process, selected with -DCASE_<op>; Frama-C gets the same macro through
   -cpp-extra-args.  The prefix (two printf calls) is UB-free. */
#include <limits.h>
#include <stdio.h>

int f_add(void) { return INT_MAX + 1; }
int f_div(void) { return INT_MIN / -1; }
int f_mod(void) { return INT_MIN % -1; }
int f_shl(void) { return 1 << 31; }
int f_neg(void) { return -INT_MIN; }
int f_shl_neg(void) { return -1 << 1; }

int main(void) {
  int r = 0;
  printf("prefix: before the operation\n");
  fflush(stdout);
#if defined(CASE_add)
  r = f_add();
#elif defined(CASE_div)
  r = f_div();
#elif defined(CASE_mod)
  r = f_mod();
#elif defined(CASE_shl)
  r = f_shl();
#elif defined(CASE_neg)
  r = f_neg();
#elif defined(CASE_shl_neg)
  r = f_shl_neg();
#endif
  printf("r = %d\n", r);
  return 0;
}
