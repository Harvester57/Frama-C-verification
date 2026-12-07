/* Control: same-type int** write correctly updates x to 0. */
/*@ ensures \result == 0; */
int f(void) {
    int x = 1;
    int *p = &x;
    int **qq = &p;
    **qq = 0;
    return x;
}
