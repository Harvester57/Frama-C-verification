/* GH #123 (package 199, case from): -from-verify-assigns validates
   'assigns *p \from \nothing' while *p receives g.
   Frama-C analyses the __FRAMAC__ branch (the package case verbatim).
   The native build takes g and the target selector from argv, so two
   runs can differ only in g. */
#include <stdio.h>
#include <stdlib.h>

volatile int nondet;
int a, b, g;

/*@ assigns *p \from \nothing; */
void f(int *p) {
  *p = g;
}

int main(int argc, char **argv) {
#ifdef __FRAMAC__
  g = nondet;
  int *p = nondet ? &a : &b;
#else
  if (argc != 3) return 2;
  g = atoi(argv[1]);
  int *p = atoi(argv[2]) ? &a : &b;
#endif
  f(p);
  printf("input g=%d target=%s; after f(p): a=%d b=%d\n",
         g, p == &a ? "a" : "b", a, b);
  return 0;
}
