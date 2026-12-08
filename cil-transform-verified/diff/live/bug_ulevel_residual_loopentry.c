/* bug_ulevel_residual_loopentry (#246): -ulevel N leaves \at(e, LoopEntry)
   unchanged in the residual loop, where it then denotes the state after N
   iterations; WP proves an assertion false at x == 2 (LoopEntry x is 0). */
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
