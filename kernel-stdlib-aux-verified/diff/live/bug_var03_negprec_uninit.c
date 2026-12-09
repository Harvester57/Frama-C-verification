#include <stdio.h>

int main(void) {
  char non_nul[2] = {'a', 'b'};
  printf("%.*s", -1, (char *)0);
  printf("%.*s", -1, non_nul);
  int x;
  int r = sscanf("abc", "%d", &x);
  if (r == 0) {
    /*@ assert bug_uninit_x: \initialized(&x); */
    return x;
  }
  return 0;
}
