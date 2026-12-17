/* Deterministic ISO C99 entry harness for musl 1.2.5 IEEE-754 math library TUs.
 * Pairs with verbatim /home/opam/corpus/musl/src/math/ TUs using
 * compat/musl_math_compat/math.h to avoid glibc <math.h> __sin conflicts.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stddef.h>
#include <stdint.h>

double musl_fabs(double);
double musl_copysign(double, double);
double musl_frexp(double, int *);
double __math_xflow(uint32_t, double);
double __math_oflow(uint32_t);
double __math_uflow(uint32_t);
double __math_invalid(double);

int main(void) {
    int ex;
    double a;
    double b;
    double neg_b;
    double m;
    double xf;
    double uf;
    double sum;

    ex = 0;
    a = musl_fabs(-3.5);
    b = musl_copysign(2.25, -1.0);
    neg_b = -b;
    m = musl_frexp(12.0, &ex);
    xf = __math_xflow(0U, 1.0);
    uf = __math_uflow(0U);
    sum = a + neg_b + m;

    if (ex != 4) {
        return 1;
    }
    if (xf < 0.0) {
        return 2;
    }
    if (uf < 0.0) {
        return 3;
    }
    if (sum < 6.0) {
        return 4;
    }
    if (sum > 7.0) {
        return 5;
    }
    return 0;
}
