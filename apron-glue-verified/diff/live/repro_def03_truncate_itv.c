/* Live reproducer for DEF-APRON-03 (#120):
   truncate_interval has inverted overflow guards, clamping wraparound
   intervals and turning out-of-range uncoerced formals into Bottom. */
#include <stdio.h>

static unsigned char g_byte = 0u;

static void take_byte(unsigned char b) {
  /*@ assert b == 2u; */
  g_byte = b;
}

int main(void) {
  unsigned char x = 250u;
  unsigned char y = (unsigned char)(x + 8u);
  take_byte(y);
  /*@ assert g_byte == 2u; */
  printf("g_byte=%u\n", (unsigned int)g_byte);
  return 0;
}
