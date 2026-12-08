#include <stdio.h>
int main(void){
  for (int i = -2; i < 12; i++) {
    switch (i) {
    case -2 ... -1: printf("n"); break;
    case 1 ... 3: printf("a"); /* fallthrough */
    case 4: printf("b"); break;
    case 5 ... 5: printf("c"); break;
    case 7 ... 9: printf("d"); continue;
    default: printf("_");
    }
    printf(".");
  }
  printf("\n");
  char c = 'm';
  switch (c) { case 'a' ... 'f': printf("lo\n"); break; case 'g' ... 'z': printf("hi\n"); break; }
  return 0;
}
