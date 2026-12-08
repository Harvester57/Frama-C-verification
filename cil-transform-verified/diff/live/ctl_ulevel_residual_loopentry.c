/* ctl_ulevel_residual_loopentry (#246 control): the same source without
   -ulevel; WP does not prove the false assertion. */
int main(void) {
  int x = 0;
  /*@ loop invariant 0 <= x <= 10;
      loop assigns x; */
  while (x < 10) {
    if (x >= 2) {
      /*@ assert entry: \at(x, LoopEntry) == 2; */
    }
    x++;
  }
  return x;
}
