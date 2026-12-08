int f(unsigned long long u) {
  int r = 0;
  switch (u) {
    case 0xFFFFFFFFFFFFFFFFULL: r = 1; break;
    default: r = 2;
  }
  return r;
}
