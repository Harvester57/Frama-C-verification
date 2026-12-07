/* Control: distinct global variables genuinely satisfy &x != &y. */
int x, y;
/*@ ensures &x != &y; */
void f(void) {
    x = 1;
    y = 2;
}
