/* PART-01 (GitHub #68, soundness): -eva-hierarchical-convergence reset_store */
#ifdef CONCRETE
#include <stdio.h>
#endif
int g = 0;
void f(void) {
    for (int i = 0; i < 200; i++)
        for (int j = 0; j < 200; j++)
            if (i == 0) g = 42;
}
int main(void) {
    g = 0;
    f();
    g = 99;
    f();
#ifdef CONCRETE
    printf("CONCRETE g=%d\n", g);
#else
    /*@ assert g == 99; */
#endif
    return 0;
}
