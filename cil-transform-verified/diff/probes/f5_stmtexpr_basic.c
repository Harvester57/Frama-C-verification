#include <stdio.h>
int cnt;
int f(int v){ cnt++; return v; }
int main(void){
  int a = ({ int t = f(3); t * 2; });
  int b = ({ int t = 5; if (f(1)) t += 1; t; }) + ({ f(2); });
  long long c = ({ char ch = 200; ch; });
  unsigned char d = ({ int big = 300; big; });
  double e = ({ int i = 7; i / 2; });
  printf("%d %d %lld %d %g %d\n", a, b, c, d, e, cnt);
  return 0;
}
