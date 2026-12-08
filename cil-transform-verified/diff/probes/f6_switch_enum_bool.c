#include <stdio.h>
enum E { A = -3, B = 0, C = 4000000000u };
int main(void){
  enum E e = C;
  switch (e) { case A: printf("A "); break; case C: printf("C "); break; default: printf("d "); }
  _Bool b = 7;
  switch (b) { case 1: printf("t "); break; case 0: printf("f "); break; }
  printf("%d\n", (int)sizeof(enum E));
  return 0;
}
