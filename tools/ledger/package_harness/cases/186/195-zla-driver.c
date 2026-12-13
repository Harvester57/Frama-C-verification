/* Driver for GH #195 (package 186, case zla). GNU C zero-length arrays: Frama-C needs -machdep gcc_x86_64. */
#include <stdio.h>
#include <stdlib.h>

struct S { int n; int a[0]; };

int f(int i) {
  struct S s;
  s.n = 0;
  s.a[i] = 1;
  return s.a[i];
}

int g(int i) {
  int a[0];
  return a[i];
}

int ctrl(struct S *p, int i) { return p->a[i]; }

volatile int vi1 = 1;
volatile int vi0 = 0;

int main(int argc, char **argv) {
  char m = argc > 1 ? argv[1][0] : 'n';
  printf("mode=%c\n", m);
  fflush(stdout);
  if (m == 'n') {
    struct S *p = calloc(1, sizeof(struct S) + 2 * sizeof(int));
    if (!p) return 1;
    printf("ctrl(heap with room for a[0..1], 1)=%d\n", ctrl(p, vi1));
    free(p);
  } else if (m == 'f') {
    printf("f(1)=%d\n", f(vi1));
  } else if (m == 'F') {
    printf("f(0)=%d\n", f(vi0));
  } else if (m == 'g') {
    printf("g(0)=%d\n", g(vi0));
  } else if (m == 'c') {
    struct S *p = calloc(1, sizeof(struct S));
    if (!p) return 1;
    printf("ctrl(heap of sizeof(struct S)=%d, 1)=%d\n", (int)sizeof(struct S), ctrl(p, vi1));
    free(p);
  }
  return 0;
}
