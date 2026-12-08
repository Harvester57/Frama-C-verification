#include <stdio.h>
struct S { unsigned u : 3; int s : 3; };
int main(void){
  struct S x = {7, 3};
  x.s += 1;
  switch (x.u + 1) { case 8: printf("8 "); break; case 0: printf("0 "); break; default: printf("d "); }
  switch (x.s) { case -4: printf("m4 "); break; case 4: printf("p4 "); break; default: printf("d "); }
  printf("\n");
  return 0;
}
