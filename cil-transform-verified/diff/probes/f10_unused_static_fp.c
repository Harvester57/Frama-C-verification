#include <stdio.h>
static int hidden(int v){ return v * 7; }
static int hidden2(int v){ return v + 7; }
struct T { int (*fp)(int); int k; };
static struct T table[] = { { hidden, 1 }, { hidden2, 2 } };
static int (*gfp)(int) = hidden2;
int main(void){
  int s = 0;
  for (int i = 0; i < 2; i++) s += table[i].fp(table[i].k);
  printf("%d %d\n", s, gfp(1));
  return 0;
}
