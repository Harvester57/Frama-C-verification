/* Control for INIT-02 (#63): under -lib-entry, mutable union u.b is initialized to Top. */
union U { int a; int b; };
union U u = { 42 };
int main(void) {
  int r = u.b;
  /*@ assert r == 42; */
  return r;
}
