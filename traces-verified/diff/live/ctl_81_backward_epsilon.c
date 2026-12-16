void main(int a, int b, int n) {
  int i = 0, x = 0;
  while (i < n) {
    if (a) { x = 1; } else { x = 2; }
    if (b) break;
    i++;
  }
  (void)x;
}
