/* Control: same-type int* write under Typed+cast correctly proves x == 2. */
/*@ ensures \result == 2; */
int f(void) {
    int x = 1;
    *(int *)&x = 2;
    return x;
}
