#include <stdio.h>
int sum(int r, int c, int m[r][c]){ int s = 0; for (int i=0;i<r;i++) for (int j=0;j<c;j++) s += m[i][j]*(i+1); return s; }
int main(void){
  int r = 3, c = 4;
  int m[r][c];
  for (int i=0;i<r;i++) for (int j=0;j<c;j++) m[i][j] = i*10+j;
  int (*p)[c] = m; p++;
  printf("%d %d %d\n", sum(r, c, m), (*p)[2], (int)sizeof(*p));
  return 0;
}
