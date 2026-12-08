/* bug_ulevel_invariant_residual_only (#250): -ulevel N keeps the loop
   invariant on the residual loop only, so its establishment is checked
   after N iterations; Eva validates x >= 2, false at loop entry (x == 0). */
int main(void) {
  int x = 0;
  /*@ loop invariant inv: x >= 2;
      loop assigns x; */
  while (x < 10) x++;
  return x;
}
