#include <stdio.h>
int main(void){
  int s = 0;
  for (int i = 0; i < 5; i++) {
    static int cnt = 10;
    static int arr[2];
    cnt++; arr[i & 1] += cnt;
    s += cnt;
  }
  static int z;
  printf("%d %d\n", s, z);
  return 0;
}
