#include <stdio.h>
int main(void){
  volatile double z = 0.0;
  double nan = z / z, pz = 0.0, nz = -0.0;
  printf("%d %d %d %d %d %d\n", nan < 1, nan >= 1, !(nan == nan), pz == nz, 1/pz > 0, 1/nz < 0);
  float f = 0.1f; double d = 0.1;
  printf("%d %d %d\n", f == d, f == 0.1f, (double)f == (float)d);
  return 0;
}
