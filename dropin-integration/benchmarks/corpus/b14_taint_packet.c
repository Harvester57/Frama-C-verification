/* b14: a tiny packet parser. The receive buffer is the taint source; the
 * parsed header fields and the payload checksum derive from it, while the
 * protocol constants and the frame counter do not. */
#include <stdint.h>
#include <stdio.h>
#include "bench.h"

#define RX_SIZE 32
#define MAGIC 0xA5u

struct header {
  unsigned magic_expected;
  unsigned kind;
  unsigned length;
};

unsigned char rx[RX_SIZE];
unsigned payload_sum;
unsigned frame_checksum;
int frames_parsed;
unsigned header_kind;

static void receive(unsigned char *buf, int n, unsigned seed)
{
  int i;
  for (i = 0; i < n; i++) {
    seed = seed * 1103515245u + 12345u;
    buf[i] = (unsigned char)((seed >> 16) & 0xFFu);
  }
  buf[0] = (unsigned char)MAGIC;
  buf[1] = 3;
  buf[2] = 40; /* oversized length field: the parser must clamp it */
}

static void parse_header(const unsigned char *buf, struct header *h)
{
  h->magic_expected = MAGIC;
  h->kind = buf[1];
  h->length = buf[2];
}

static unsigned sum_payload(const unsigned char *buf, unsigned len)
{
  unsigned s = 0;
  unsigned i;
  for (i = 0; i < len; i++)
    s += buf[3u + i];
  return s;
}

static unsigned fletcher8(const unsigned char *buf, int n)
{
  unsigned a = 0, b = 0;
  int i;
  for (i = 0; i < n; i++) {
    a = (a + buf[i]) % 255u;
    b = (b + a) % 255u;
  }
  return (b << 8) | a;
}

int main(void)
{
  struct header h;
  int round;
  unsigned len;

  receive(rx, RX_SIZE, 2024u);
  /*@ taint rx[0 .. 31]; */

  for (round = 0; round < 4; round++)
    frames_parsed++;

  parse_header(rx, &h);
  len = h.length;
  if (len > RX_SIZE - 3)
    len = RX_SIZE - 3;
  /*@ assert len <= 29; */
  DROPIN_CHECK(len <= 29);

  payload_sum = sum_payload(rx, len);
  frame_checksum = fletcher8(rx, RX_SIZE);
  header_kind = h.kind;

  /*@ assert h.magic_expected == 0xA5; */
  DROPIN_CHECK(h.magic_expected == 0xA5);
  /*@ assert frame_checksum <= 0xFFFF; */
  DROPIN_CHECK(frame_checksum <= 0xFFFF);
  /*@ assert frames_parsed == 4; */
  DROPIN_CHECK(frames_parsed == 4);

  /*@ assert \tainted(payload_sum); */
  /*@ assert \tainted(header_kind); */
  /*@ assert !\tainted(h.magic_expected); */
  /*@ assert !\tainted(frames_parsed); */

  printf("ORACLE payload_sum %u\n", payload_sum);
  printf("ORACLE frame_checksum %u\n", frame_checksum);
  printf("ORACLE frames_parsed %d\n", frames_parsed);
  printf("ORACLE header_kind %u\n", header_kind);
  return 0;
}
