/* INIT-02 / GitHub issue #63 (Soundness):
 * initialization.ml:249-270,296-308 (-lib-entry pins const union member over mutable member).
 */
union U { const int a; int b; };
union U u = { 42 };
int main(void) {
  int r = u.b;
  /*@ assert r == 42; */
  return r;
}
