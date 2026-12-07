volatile int nondet;
/*@ assigns \result \from a, b;
    behavior never:
      assumes a != b;
      ensures a == 7;
    behavior eq:
      assumes a == b;
      ensures \result == 0;
    complete behaviors;
*/
int f(int a, int b) {
  return a != b;
}

int main(void) {
  int a = nondet % 2;
  int b = a;
  return f(a, b);
}
