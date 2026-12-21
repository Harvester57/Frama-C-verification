/* Adversarial Bridge-43 (Tier D2): Call to an unwhitelisted external variadic
   function (`custom_unwhitelisted_log`) outside the 9-entry audited libc
   variadic catalogue (`printf`, `fprintf`, `snprintf`, `vsnprintf`, `sscanf`,
   `syslog`, `open`, `fcntl`, `ioctl`).
   Rocq `validate_vararg_extern_table_audited` MUST reject fail-closed with
   UnresolvedExtern and 0 binaries emitted.
   Expected gate: bridge_gate, diagnostic: UnresolvedExtern. */
#include <stdint.h>

/*@ assigns \nothing; */
extern int custom_unwhitelisted_log(const char *fmt, ...);

int main(void) {
  int r = custom_unwhitelisted_log("val=%d\n", 42);
  return (r == 0) ? 0 : 0;
}
