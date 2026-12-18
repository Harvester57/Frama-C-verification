/* #79 (traces_top_loop_ops_crash):
   With -eva-domains-function traces:main, main enters a loop (UnrollLoop) and
   calls f which widens its own loop stmt', crashing Traces.widen at
   traces_domain.ml:766 (assert (Stmt.equal stmt' stmt)). */
int f(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += i;
  return s;
}
int main(void) {
  int r = 0;
  for (int k = 0; k < 5; k++) r += f(k);
  return r;
}
