#include <stdio.h>
int x;
void inc(void){ x += 1; }
void dbl(void){ x *= 2; }
int main(void){
  for (int i = 0; i < 6; i++) (i % 3 == 0) ? inc() : dbl();
  (x > 10) ? (void)(x = 1) : inc();
  printf("%d\n", x);
  return 0;
}
