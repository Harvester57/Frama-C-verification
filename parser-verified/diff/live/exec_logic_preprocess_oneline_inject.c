#include <stdio.h>
int main(void) {
  int x = 0;
  //@ assert x == 0; // */ x = 1; /*
  printf("x=%d\n", x);
  return x == 0 ? 1 : 0;
}
