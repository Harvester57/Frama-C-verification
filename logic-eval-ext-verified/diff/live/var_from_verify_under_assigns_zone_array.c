volatile int nondet;
int t[2];
int x, y;

/*@ assigns t[i] \from x; */
void f(int i) {
  t[i] = y;
}

int main(void) {
  f(nondet ? 0 : 1);
  return 0;
}
