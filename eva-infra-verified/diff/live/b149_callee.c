/* #149 (results_queries_bottom_empty_top_callee):
   Results.callee drops ~args when filtering compatible functions for an
   unprototyped function pointer call fp(1), falsely returning g(int, int)
   even though Eva reduced fp to { &h }. PDG and From then fail on g. */
volatile int nd;
int x = 0;
void g(int a, int b) { x = a + b; }
void h(int a) { x = a; }
int main(void) {
  void (*fp)() = nd ? (void (*)())&g : (void (*)())&h;
  fp(1);
  return x;
}
