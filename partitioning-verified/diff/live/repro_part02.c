/* PART-02 (GitHub #69, non-termination): Skip with //@ merge at goto WTO head */
volatile int nd;
int main(void) {
    int x = 0;
L:
    //@ merge x;
    x++;
    if (nd) goto L;
    return x;
}
