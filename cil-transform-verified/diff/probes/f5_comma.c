#include <stdio.h>
int cnt;
int f(int v){ cnt = cnt * 10 + v; return v; }
int main(void){
  int a = (f(1), f(2), f(3));
  int b = 0;
  b = (f(4), b += 5, b * 2);
  int arr[3] = {0};
  int t6 = (f(6), 7); arr[(f(5), 1)] = t6;
  for (int i = 0, j = 10; i < j; i += 3, j -= 2) b++;
  unsigned char c = (f(7), 300);
  printf("%d %d %d %d %ld\n", a, b, arr[1], c, (long)cnt);
  return 0;
}
