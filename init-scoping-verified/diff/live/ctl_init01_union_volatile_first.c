/* Control for INIT-01 (#62): volatile member in first union position is initialized to Top. */
union U { volatile int i; char c; };
union U u;
int main(void) {
  int r = u.i;
  /*@ assert r == 0; */
  return r;
}
