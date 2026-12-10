/* Adversarial Multi-TU 02 (TU A): struct Packet with { tag (u8), val (i32) } layout. */
#include <stdint.h>

struct Packet {
  uint8_t tag;
  int32_t val;
};

int32_t read_packet_val(const struct Packet *p) {
  return p->val;
}
