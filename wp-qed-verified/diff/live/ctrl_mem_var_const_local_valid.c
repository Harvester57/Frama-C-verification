/* Control: non-const local variable is genuinely \valid(&x) and \valid(p). */
void f(void) {
    int x = 1;
    int *p = &x;
    /*@ check \valid(&x); */
    /*@ check \valid(p); */
}
