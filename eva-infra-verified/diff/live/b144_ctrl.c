struct S { int x : 4; };
int main(void) {
  struct S s = { 0 };
  return s.x + 1;
}
