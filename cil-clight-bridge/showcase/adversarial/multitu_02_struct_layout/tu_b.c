/* Adversarial Multi-TU 02 (TU B): divergent struct Packet field order { val (i32), tag (u8) }.
   Expected gate: bridge_gate, diagnostic: CrossTuCompositeMismatch. */
#include <stdint.h>

struct Packet {
  int32_t val;
  uint8_t tag;
};

extern int32_t read_packet_val(const struct Packet *p);

int main(void) {
  struct Packet p;
  p.val = 42;
  p.tag = 1U;
  return read_packet_val(&p) - 42;
}
