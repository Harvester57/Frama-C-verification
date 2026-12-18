/* Control for PART-02: same goto loop without //@ merge on Skip */
volatile int nd;
int main(void) {
    int x = 0;
L:
    x++;
    if (nd) goto L;
    return x;
}
