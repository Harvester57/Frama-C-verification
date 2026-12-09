/* Adversarial UB-05: Typedef'd float-to-int overflow (upstream Frama-C #192).
   Vanilla Frama-C rtegen silently misses this RTE alarm because of the typedef
   on double; Unified Drop-In v4 Rte_core catches it and blocks compilation.
   Expected gate: ub_and_spec_gate (no binary produced). */
#include <stdint.h>

typedef double sensor_f64_t;
typedef int32_t actuator_i32_t;

int main(void) {
  sensor_f64_t reading = 1.0e12;
  actuator_i32_t cmd = (actuator_i32_t)reading;
  return cmd == 0 ? 0 : 1;
}
