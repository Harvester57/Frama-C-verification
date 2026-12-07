/* b09: integrity checksums over a message buffer: table-driven CRC-32,
 * bitwise CRC-16/CCITT, Adler-32 and an Internet (one's complement)
 * checksum. The same message block is re-checked several times with
 * identical arguments, as a retransmission loop would. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "bench.h"

#define MSG 48

static uint32_t crc_table[256];

unsigned crc32_value;
unsigned crc16_value;
unsigned adler_value;
unsigned inet_value;
int retries_ok;

static void crc32_init(void)
{
  uint32_t c;
  int n, k;
  for (n = 0; n < 256; n++) {
    c = (uint32_t)n;
    for (k = 0; k < 8; k++)
      c = (c & 1u) ? 0xEDB88320u ^ (c >> 1) : c >> 1;
    crc_table[n] = c;
  }
}

static uint32_t crc32(const uint8_t *buf, int len)
{
  uint32_t c = 0xFFFFFFFFu;
  int i;
  for (i = 0; i < len; i++)
    c = crc_table[(c ^ buf[i]) & 0xFFu] ^ (c >> 8);
  return c ^ 0xFFFFFFFFu;
}

static uint16_t crc16_ccitt(const uint8_t *buf, int len)
{
  uint16_t crc = 0xFFFFu;
  int i, b;
  for (i = 0; i < len; i++) {
    crc = (uint16_t)(crc ^ (uint16_t)(buf[i] << 8));
    for (b = 0; b < 8; b++)
      crc = (crc & 0x8000u) ? (uint16_t)((crc << 1) ^ 0x1021u)
                            : (uint16_t)(crc << 1);
  }
  return crc;
}

static uint32_t adler32(const uint8_t *buf, int len)
{
  uint32_t a = 1u, b = 0u;
  int i;
  for (i = 0; i < len; i++) {
    a = (a + buf[i]) % 65521u;
    b = (b + a) % 65521u;
  }
  return (b << 16) | a;
}

static uint16_t inet_checksum(const uint8_t *buf, int len)
{
  uint32_t sum = 0;
  int i;
  for (i = 0; i + 1 < len; i += 2)
    sum += (uint32_t)((buf[i] << 8) | buf[i + 1]);
  if (len % 2 == 1)
    sum += (uint32_t)(buf[len - 1] << 8);
  while (sum >> 16)
    sum = (sum & 0xFFFFu) + (sum >> 16);
  return (uint16_t)~sum;
}

int main(void)
{
  static const char text[] = "The quick brown fox jumps over the lazy dog.";
  uint8_t msg[MSG];
  int len, round;
  uint32_t first;

  len = (int)strlen(text);
  memset(msg, 0, sizeof msg);
  memcpy(msg, text, (size_t)len);
  crc32_init();
  /*@ assert crc_table[0] == 0; */
  DROPIN_CHECK(crc_table[0] == 0);

  first = crc32(msg, len);
  for (round = 0; round < 6; round++)
    if (crc32(msg, len) == first)
      retries_ok++;
  /*@ assert retries_ok == 6; */
  DROPIN_CHECK(retries_ok == 6);
  crc32_value = first;

  crc16_value = crc16_ccitt(msg, len);
  /*@ assert crc16_value <= 0xFFFF; */
  DROPIN_CHECK(crc16_value <= 0xFFFF);
  adler_value = adler32(msg, len);
  /*@ assert (adler_value & 0xFFFF) < 65521; */
  DROPIN_CHECK((adler_value & 0xFFFF) < 65521);
  inet_value = (unsigned)inet_checksum(msg, len) + inet_checksum(msg, len + 1);
  /*@ assert inet_value <= 2 * 0xFFFF; */
  DROPIN_CHECK(inet_value <= 2 * 0xFFFF);

  printf("ORACLE crc32_value %u\n", crc32_value);
  printf("ORACLE crc16_value %u\n", crc16_value);
  printf("ORACLE adler_value %u\n", adler_value);
  printf("ORACLE inet_value %u\n", inet_value);
  printf("ORACLE retries_ok %d\n", retries_ok);
  return 0;
}
