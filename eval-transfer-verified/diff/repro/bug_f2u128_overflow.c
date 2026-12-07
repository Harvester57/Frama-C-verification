#include <stdio.h>
int main(void) {
  float f = 1.5f;
  unsigned __int128 u = (unsigned __int128)f;   /* well defined: u == 1 */
  printf("%d\n", (int)u);
  return 0;
}
