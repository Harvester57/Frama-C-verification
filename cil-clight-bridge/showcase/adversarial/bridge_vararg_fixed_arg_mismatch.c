/* Adversarial Bridge-44 (Tier D2): Fixed-prefix parameter/argument type
   mismatch on a whitelisted variadic extern (`snprintf`): Frama-C sees
   `unsigned long` for the fixed size parameter while CompCert sees
   `unsigned int`.
   Rocq `check_vararg_sig_pair` / `validate_vararg_call_args_bf` MUST reject
   fail-closed with CrossTuInterfaceMismatch and 0 binaries emitted.
   Expected gate: bridge_gate, diagnostic: CrossTuInterfaceMismatch. */
#include <stdint.h>

#ifdef __COMPCERT__
extern int snprintf(char *dst, unsigned int sz, const char *fmt, ...);
#else
/*@ assigns dst[0..7] \from sz, fmt; */
extern int snprintf(char *dst, unsigned long sz, const char *fmt, ...);
#endif

int main(void) {
  char buf[8];
  buf[0] = '\0';
#ifdef __COMPCERT__
  int n = snprintf(buf, 8U, "%d", 7);
#else
  int n = snprintf(buf, 8UL, "%d", 7);
#endif
  return (n >= 0) ? 0 : 1;
}
