#include <stdio.h>
#ifdef __FRAMAC__
#include <__fc_builtin.h>
#endif

struct S { char c; int i; };

static int sum(struct S p) { return p.c + p.i; }

int main(int argc, char **argv) {
  setvbuf(stdout, NULL, _IONBF, 0);
  struct S a[2];
  a[0].c = 1; a[0].i = 2;
  a[1].c = 3; a[1].i = 4;
#ifdef __FRAMAC__
  int k = Frama_C_interval(0, 1);
  Frama_C_domain_show_each(a[k]);
  Frama_C_show_each_after(k);
#else
  int k = argc > 1;
#endif
  struct S s = a[k];
  int r = sum(a[k]);
  a[k] = s;
#ifdef __FRAMAC__
  Frama_C_show_each_fields(a[k].c, a[k].i, s.c, s.i, r);
#endif
  if (a[k].c == 3) {
#ifdef __FRAMAC__
    Frama_C_show_each_c3(k);
#endif
    printf("a[k].c == 3 with k=%d\n", k);
  }
  printf("k=%d a[k].c=%d a[k].i=%d s.c=%d s.i=%d sum=%d ret=%d\n", k, a[k].c, a[k].i, s.c, s.i, r, a[k].c + a[k].i);
  return a[k].c + a[k].i;
}
