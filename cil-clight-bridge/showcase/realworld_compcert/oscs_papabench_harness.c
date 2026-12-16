/* Deterministic ISO C99 entry harness for OSCS PapaBench UAV math & control core.
 * Pairs with verbatim /home/opam/corpus/oscs/papabench/sw/lib/c/pp_math.c.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include "pp_math.h"

int main(void) {
    double a1 = pp_atan2(1.0, 1.0);
    double a2 = pp_atan2(-1.0, 2.0);
    double s1 = pp_sin(0.5);
    double s2 = pp_sin(-0.5);
    double q1 = pp_sqrt(4.0);
    double q2 = pp_sqrt(9.0);
    double acc = a1 + a2 + s1 + s2 + q1 + q2;

    if (q1 < 1.9) {
        return 1;
    }
    if (q1 > 2.1) {
        return 1;
    }
    if (q2 < 2.9) {
        return 2;
    }
    if (q2 > 3.1) {
        return 2;
    }
    if (acc < -100.0) {
        return 3;
    }
    if (acc > 100.0) {
        return 3;
    }
    return 0;
}
