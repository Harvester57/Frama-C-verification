#include <stdio.h>
int main(void){
  int s = 0;
  //@ loop unfold 2;
  for (int i = 0; i < 7; i++) {
    int t = i * 2;
    if (i == 1) continue;
    if (i == 5) break;
    t--;
    s = s * 2 + t;
  }
  int k = 0;
  /*@ loop unfold 3; */
  while (k < 10) { k += 3; if (k == 6) continue; s++; }
  printf("%d %d\n", s, k);
  return 0;
}
