/* #79 (traces_top_loop_ops_crash):
   With -eva-domains-function traces:main, callee f enters a loop while traces
   state is still Base _, crashing Traces.widen at traces_domain.ml:761. */
int f(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += i;
  return s;
}
int main(void) {
  return f(10);
}
