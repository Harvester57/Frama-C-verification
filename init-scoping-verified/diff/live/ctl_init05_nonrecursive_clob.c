/* Control for INIT-05 (#66): non-recursive two-function version succeeds with res == 2. */
int res = 0;
void f1(int *px, int **pp) {
  *pp = px;
}
void f2(void) {
  int x = 2;
  int *p = 0;
  f1(&x, &p);
  res = *p;
  /*@ assert res == 2; */
}
int main(void) {
  f2();
  return res;
}
