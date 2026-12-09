#include <ctype.h>
#include <string.h>

int main(void) {
  int c = strcmp("a", "b");
  int b = isblank(' ');
  /*@ assert ctl_strcmp_order: c < 0 && b != 0; */
  return 0;
}
