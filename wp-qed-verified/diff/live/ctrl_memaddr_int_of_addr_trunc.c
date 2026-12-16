/* Control: small address 100ULL fits in 32-bit pointer without truncation. */
/*@ assigns \nothing;
    ensures \result == 100ULL;
*/
unsigned long long f(void) {
  unsigned long long a = 100ULL;
  void *p = (void *)a;
  return (unsigned long long)p;
}
