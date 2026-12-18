/* INIT-01 / GitHub issue #62 (Soundness):
 * initialization.ml:206-210,234 (Cil.makeZeroInit skips non-first volatile union member).
 */
union U { char c; volatile int i; };
union U u;
int main(void) {
  int r = u.i;
  /*@ assert r == 0; */
  return r;
}
