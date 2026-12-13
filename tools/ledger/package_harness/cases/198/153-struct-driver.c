/* Driver for GH #153 (package 198, case struct). Frama-C sees Frama_C_assert; gcc/clang call concrete_assert on the same line. */
struct S { int a; int b; };
#ifdef __FRAMAC__
void Frama_C_assert(struct S);
#define CHECK Frama_C_assert
#else
#include <stdio.h>
/* gcc/clang only: Frama_C_assert(x) asks whether x is non-zero; for a struct, whether a member is non-zero. */
__attribute__((noinline)) static void concrete_assert(struct S s) {
  printf("concrete_assert entered\n");
  fflush(stdout);
  if (s.a != 0 || s.b != 0)
    printf("nonzero\n");
  else
    printf("zero\n");
}
#define CHECK concrete_assert
#endif

int main(void) {
  struct S s2 = { 0, 1 };
  CHECK(s2);
  return 0;
}
