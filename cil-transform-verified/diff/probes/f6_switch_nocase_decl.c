#include <stdio.h>
int main(void){
  int x = 2, r = 0;
  switch (x) {
    int t;           /* declaration skipped */
  case 1: t = 5; r = t; break;
  case 2: t = 7; r = t * 2;
    { case 3: r += 1; }
    break;
  }
  switch (x) r = 99;  /* no case: body unreachable */
  switch (x) case 2: r += 1000;
  printf("%d\n", r);
  return 0;
}
