/* Evidence for bug_const_subst_zero_fallback: the out-of-bounds read
   tab[5] of the reproducer, executed; built with gcc -fsanitize=address it
   is reported as a global-buffer-overflow. */
const int tab[3] = { 10, 20, 30 };
volatile int five = 5;
int main(void) { return tab[five] == 77; }
