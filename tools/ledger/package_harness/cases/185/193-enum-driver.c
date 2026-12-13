/* Driver for GH #193 (package 185, case enum). Functions copied from the case. */
#include <stdio.h>

enum E { A, B };

enum E f(double d) { return (enum E)d; }
unsigned ctrl(double d) { return (unsigned)d; }

volatile double big_d = -1e20;
volatile double ok_d = 1.0;

int main(int argc, char **argv) {
  char m = argc > 1 ? argv[1][0] : 'n';
  double d = (m == 'n') ? ok_d : big_d;
  printf("mode=%c d=%g\n", m, d);
  fflush(stdout);
  if (m == 'n') {
    printf("f=%u ctrl=%u\n", (unsigned)f(d), ctrl(d));
  } else if (m == 'f') {
    printf("f=%u\n", (unsigned)f(d));
  } else if (m == 'c') {
    printf("ctrl=%u\n", ctrl(d));
  }
  return 0;
}
