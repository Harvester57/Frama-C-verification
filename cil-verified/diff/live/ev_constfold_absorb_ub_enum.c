/* Evidence for bug_constfold_absorb_ub (constant expression form):
   0 * (1 / 0) is not an integer constant expression (C99 6.6p3-4); gcc and
   clang reject the enumerator, the Frama-C kernel accepts it without any
   error or warning. */
enum { E = 0 * (1 / 0) };
int main(void) { return E; }
