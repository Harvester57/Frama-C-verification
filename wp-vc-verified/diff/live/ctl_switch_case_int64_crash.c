/*@ assigns \nothing; */
int f(unsigned long long u) {
  int r = 0;
  switch (u) {
    case 0x7FFFFFFFFFFFFFFFULL: r = 1; break;
    default: r = 2;
  }
  //@ assert A: u == 9223372036854775807 ==> r == 1;
  return r;
}
