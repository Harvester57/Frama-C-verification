/* Driver for GH #151 (package 198, case clob). Frama-C sees the case verbatim (declaration + contract only). */
#ifndef __FRAMAC__
#include <stdio.h>
#endif
void *g;

/*@ assigns g \from p;
    assigns \result \from p; */
unsigned long my_offset(void *p);

#ifndef __FRAMAC__
/* gcc/clang only: a body allowed by the contract (stores p in g; offset of &local is 0). */
unsigned long my_offset(void *p) { g = p; return 0; }
#endif

void helper(void) {
  int local = 42;
  (void)my_offset(&local);
}

int main(void) {
  helper();
  void *q = g;
#ifdef DEREF
  int v = *(int *)q;
#ifndef __FRAMAC__
  printf("*q=%d\n", v);
#endif
#endif
#ifndef __FRAMAC__
  printf("q!=0: %d\n", q != 0);
#endif
  return q != 0;
}
