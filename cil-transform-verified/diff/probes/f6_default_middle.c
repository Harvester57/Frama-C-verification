#include <stdio.h>
int main(void){
  for (int i = 0; i < 5; i++) {
    int r = 0;
    switch (i) {
    case 0: r += 1;
    default: r += 10;
    case 3: r += 100; break;
    case 4: r += 1000;
    }
    printf("%d ", r);
  }
  printf("\n");
  return 0;
}
