/* Control: in-bounds row slice \valid(a[2] + (0..3)) on int a[3][4] is valid. */
int a[3][4];
/*@ ensures \valid(a[2] + (0..3)); */
void f(void) {
    a[0][0] = 0;
}
