/* Driver for GH #192 (package 185, case typedef). Functions copied from the case. */
#include <stdint.h>
#include <stdio.h>

typedef int myint;

myint f1(double d) { return (myint)d; }
int32_t f2(double d) { int32_t x = d; return x; }
uint8_t f3(float d) { return (uint8_t)d; }
int ctrl(double d) { return (int)d; }

volatile double big_d = 1e10;
volatile float big_f = 1000.0f;
volatile double ok_d = 1.5;
volatile float ok_f = 1.5f;

int main(int argc, char **argv) {
  char m = argc > 1 ? argv[1][0] : 'n';
  double d = (m == 'n') ? ok_d : big_d;
  float fl = (m == 'n') ? ok_f : big_f;
  printf("mode=%c d=%g f=%g\n", m, d, (double)fl);
  fflush(stdout);
  if (m == 'n') {
    printf("f1=%d f2=%d f3=%u ctrl=%d\n", f1(d), (int)f2(d), (unsigned)f3(fl), ctrl(d));
  } else if (m == '1') {
    printf("f1=%d\n", f1(d));
  } else if (m == '2') {
    printf("f2=%d\n", (int)f2(d));
  } else if (m == '3') {
    printf("f3=%u\n", (unsigned)f3(fl));
  } else if (m == 'c') {
    printf("ctrl=%d\n", ctrl(d));
  }
  return 0;
}
