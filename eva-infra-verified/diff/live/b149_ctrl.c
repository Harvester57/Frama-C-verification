/* Control for #149: prototyped function pointer void (*fp)(int) lets
   Results.callee filter out g(int, int) without needing ~args, so PDG
   and From complete cleanly on main. */
volatile int nd;
int x = 0;
void g(int a, int b) { x = a + b; }
void h(int a) { x = a; }
int main(void) {
  void (*fp)(int) = nd ? (void (*)(int))&g : &h;
  fp(1);
  return x;
}
