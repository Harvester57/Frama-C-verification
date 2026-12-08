/* ctl_ulevel_invariant_residual_only (#250 control): the same source
   without -ulevel; Eva reports the invariant invalid. */
int main(void) {
  int x = 0;
  /*@ loop invariant inv: x >= 2;
      loop assigns x; */
  while (x < 10) x++;
  return x;
}
