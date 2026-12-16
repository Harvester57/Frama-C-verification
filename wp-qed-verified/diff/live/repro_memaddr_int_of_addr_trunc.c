/* Reproducer: wp/MemAddr.ml int_of_addr(addr_of_int(2^32)) -> 2^32 without 32-bit pointer truncation. */
/*@ assigns \nothing;
    ensures \result == 4294967296ULL;
*/
unsigned long long f(void) {
  unsigned long long a = 4294967296ULL;
  void *p = (void *)a;
  return (unsigned long long)p;
}
