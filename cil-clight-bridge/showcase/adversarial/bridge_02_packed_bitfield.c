/* Adversarial Bridge-02: Packed struct / bit-field layout divergence.
   Expected gate: bridge_gate, diagnostic: BitfieldUnsupported. */
#include <stdint.h>

struct __attribute__((packed)) PackedPacket {
  uint8_t tag;
  uint32_t payload;
};

int main(void) {
  struct PackedPacket p;
  p.tag = 1U;
  p.payload = 42U;
  int32_t res = 0;
  if (p.payload != 42U) {
    res = 1;
  }
  return res;
}
