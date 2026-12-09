/* Showcase 03: Embedded IEEE-754 flight/PID controller.
   Exercises bounded IEEE-754 double arithmetic, saturation clamping, NaN/Inf
   freedom, and typedef'd float-to-int conversions (exercising Fval_core and
   Rte_core #192/#194 in Unified Drop-In v4). */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

typedef double sensor_real_t;
typedef int32_t actuator_pwm_t;

struct PidState {
  sensor_real_t integral;
  sensor_real_t prev_err;
  sensor_real_t kp;
  sensor_real_t ki;
  sensor_real_t kd;
};

/* Pure scalar helper verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t pwm_microseconds(int32_t cmd_delta) {
  int32_t center = 1500;
  int32_t scaled = cmd_delta * 2;
  int32_t pulse = center + scaled;
  return pulse;
}

sensor_real_t clamp_real(sensor_real_t x, sensor_real_t lo, sensor_real_t hi) {
  sensor_real_t r = x;
  if (r < lo) {
    r = lo;
  }
  if (r > hi) {
    r = hi;
  }
  return r;
}

actuator_pwm_t pid_step(struct PidState *st, sensor_real_t setpoint,
                        sensor_real_t measured, sensor_real_t dt) {
  sensor_real_t err = clamp_real(setpoint - measured, -45.0, 45.0);
  sensor_real_t next_int = clamp_real(st->integral + err * dt, -20.0, 20.0);
  sensor_real_t deriv = clamp_real((err - st->prev_err) / dt, -500.0, 500.0);
  sensor_real_t raw_out = st->kp * err + st->ki * next_int + st->kd * deriv;
  sensor_real_t sat_out = clamp_real(raw_out, -200.0, 200.0);
  st->integral = next_int;
  st->prev_err = err;
  /* Typedef'd float-to-int cast verified UB-free by Fval_core + Rte_core (#192) */
  actuator_pwm_t cmd = (actuator_pwm_t)(sat_out * 1.0);
  return cmd;
}

void emit_hex32(uint32_t v) {
  int32_t shift;
  for (shift = 28; shift >= 0; shift = shift - 4) {
    uint32_t nib = (v >> (uint32_t)shift) & 0xFU;
    int32_t ch = 48;
    if (nib < 10U) {
      ch = 48 + (int32_t)nib;
    } else {
      ch = 87 + (int32_t)nib;
    }
    putchar(ch);
  }
  putchar(10);
}

int main(void) {
  struct PidState pid;
  sensor_real_t pitch = 0.0;
  sensor_real_t target = 12.5;
  sensor_real_t dt = 0.02;
  uint32_t digest = 0U;
  int32_t step;
  int32_t status = 0;

  pid.integral = 0.0;
  pid.prev_err = 0.0;
  pid.kp = 1.8;
  pid.ki = 0.25;
  pid.kd = 0.04;

  for (step = 0; step < 50000; step = step + 1) {
    actuator_pwm_t cmd = pid_step(&pid, target, pitch, dt);
    int32_t us = pwm_microseconds(cmd);
    if (us < 1000) {
      status = 1;
    }
    if (us > 2000) {
      status = 2;
    }
    pitch = clamp_real(pitch + ((sensor_real_t)cmd) * 0.002, -45.0, 45.0);
    digest = (digest * 33U) ^ (uint32_t)us;
  }

  emit_hex32(digest);
  return status;
}
