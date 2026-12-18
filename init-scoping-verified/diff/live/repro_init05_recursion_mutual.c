/* INIT-05 / GitHub issue #66 (Soundness, mutual recursion):
 * cvalue_domain.ml:179-196 (finalize_call misses dangling marking on mutual recursion).
 */
void f(int n, int *px, int **pp);
void g(int n, int *px, int **pp) { f(n, px, pp); }
void f(int n, int *px, int **pp) {
  int *p = 0;
  if (n == 2) {
    { int x = 42; g(1, &x, &p); }
    /*@ assert \dangling(&p); */
  } else if (n == 1) {
    *pp = px;
  }
}
int main(void) {
  f(2, 0, 0);
  return 0;
}
