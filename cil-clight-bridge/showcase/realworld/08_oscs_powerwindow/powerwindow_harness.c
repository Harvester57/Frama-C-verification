/* Real-World Module 08: OSCS TACLeBench Automotive PowerWindow Debounce Controller
   (verbatim upstream powerwindow_debounce.c and wcclib.c). */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

#include "wcclib.c"
#include "powerwindow_debounce.c"

static void emit_hex32(uint32_t v) {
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
  const powerwindow_char_T *err_status = (const powerwindow_char_T *)0;
  powerwindow_RT_MODEL_debounce_T deb_m;
  powerwindow_rtB_debounce_T deb_b;
  powerwindow_rtDW_debounce_T deb_dw;
  powerwindow_rtZCE_debounce_T deb_zce;
  powerwindow_boolean_T sw_in = 0U;
  powerwindow_boolean_T deb_out = 0U;
  uint32_t digest = 0U;
  int32_t step;

  powerwindow_debounce_initialize(&err_status, &deb_m, &deb_b, &deb_dw, &deb_zce);
  powerwindow_debounce_Init(&deb_b, &deb_dw);
  powerwindow_debounce_Start(&deb_dw);

  for (step = 0; step < 500; step = step + 1) {
    int32_t phase = step % 40;
    if (phase < 15) {
      sw_in = 1U;
    } else if (phase < 18) {
      sw_in = 0U;
    } else if (phase < 20) {
      sw_in = 1U;
    } else {
      sw_in = 0U;
    }

    powerwindow_debounce_main(&sw_in, &deb_out, &deb_b, &deb_dw, &deb_zce);
    digest = (digest * 31U) ^ ((uint32_t)deb_out * 17U) ^ (uint32_t)deb_dw.is_c3_debounce;
  }

  emit_hex32(digest);
  return 0;
}
