// DEFECT: bug_zero_length_var_unguarded
// ROLE: ctrl
// FRAMAC: -machdep gcc_x86_64
// UB: no
// EXPECT: present mem_access: \\valid_read\(&p->a\[i\]\)
// OBSERVED: through a pointer the same zero-length member access is guarded by \valid
#include <stdio.h>
#include <stdlib.h>
struct S { int n; int a[0]; };
int g(struct S *p, int i) { return p->a[i]; }
int main(void) {
  struct S *p = malloc(sizeof(struct S) + 2 * sizeof(int));
  if (!p) return 0;
  p->a[1] = 7;
  printf("%d\n", g(p, 1));
  free(p);
  return 0;
}
