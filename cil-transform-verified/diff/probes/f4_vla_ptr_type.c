#include <stdio.h>
int main(void){
  int n = 5;
  int (*p)[n];
  n = 2;
  int arr[3][5];
  p = arr;
  p++;
  printf("%d %d\n", (int)((char*)p - (char*)arr), (int)sizeof(*p));
  return 0;
}
