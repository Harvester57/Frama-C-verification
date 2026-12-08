/* ctl_ulevel_copy_name_capture (#251 control): the same source without
   -ulevel; the printed code recompiles to the native output 6303. */
#include <stdio.h>
int main(void) {
  int x_unfold_1 = 100, x_unfold_2 = 200, x_unfold_3 = 300, x_unfold_4 = 400, x_unfold_5 = 500, x_unfold_6 = 600;
  int s = 0;
  for (int i = 0; i < 3; i++) {
    int x = i;
    s += x + x_unfold_1 + x_unfold_2 + x_unfold_3 + x_unfold_4 + x_unfold_5 + x_unfold_6;
  }
  printf("%d\n", s);
  return 0;
}
