// DEFECT: bug_zero_length_var_unguarded
// ROLE: bug
// FRAMAC: -machdep gcc_x86_64
// UB: yes
// EXPECT: absent mem_access|index_bound: i <
// OBSERVED: only 0 <= i is emitted for an access to a zero-length array of a variable
#include <stdio.h>
struct S { int n; int a[0]; };
int f(int i) { struct S s; s.n = 0; s.a[i] = 1; return s.a[i]; }
int g(int i) { int a[0]; return a[i]; }
int main(void) { printf("%d\n", f(1)); return 0; }
