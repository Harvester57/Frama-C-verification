/* Showcase 02: Binary TLV network packet parser.
   Exercises untrusted buffer length validation, big/little-endian decoding,
   pointer arithmetic, malformed/truncated packet rejection, and checksums. */
#include <stdint.h>

/*@ assigns \nothing; */
extern int putchar(int c);

struct TlvSummary {
  int32_t count;
  uint32_t value_sum;
  uint32_t tag_xor;
  int32_t error_code;
};

/* Pure scalar helper verified by Rocq CertifiedEvaChecker post-fixpoint check */
int32_t tlv_next_offset(int32_t offset, int32_t payload_len) {
  int32_t hdr_end = offset + 3;
  int32_t next_off = hdr_end + payload_len;
  return next_off;
}

uint16_t decode_be16(const uint8_t *p) {
  uint32_t hi = (uint32_t)p[0];
  uint32_t lo = (uint32_t)p[1];
  return (uint16_t)((hi << 8U) | lo);
}

uint32_t decode_le32(const uint8_t *p) {
  uint32_t b0 = (uint32_t)p[0];
  uint32_t b1 = (uint32_t)p[1];
  uint32_t b2 = (uint32_t)p[2];
  uint32_t b3 = (uint32_t)p[3];
  return b0 | (b1 << 8U) | (b2 << 16U) | (b3 << 24U);
}

void parse_tlv_stream(const uint8_t *buf, int32_t len, struct TlvSummary *out) {
  int32_t pos = 0;
  int32_t cnt = 0;
  uint32_t vsum = 0U;
  uint32_t txor = 0U;
  int32_t err = 0;

  while (pos < len) {
    if (len - pos < 3) {
      err = 1;
      break;
    }
    uint8_t tag = buf[pos];
    uint16_t plen_u = decode_be16(buf + pos + 1);
    int32_t plen = (int32_t)plen_u;
    int32_t avail = len - pos - 3;
    if (plen > avail) {
      err = 2;
      break;
    }
    const uint8_t *payload = buf + pos + 3;
    uint32_t val = 0U;
    if (plen == 4) {
      val = decode_le32(payload);
    } else if (plen == 2) {
      uint16_t raw16 = decode_be16(payload);
      val = (uint32_t)raw16;
    } else {
      int32_t k;
      for (k = 0; k < plen; k = k + 1) {
        val = val + (uint32_t)payload[k];
      }
    }
    vsum = vsum + val;
    txor = txor ^ (uint32_t)tag;
    cnt = cnt + 1;
    pos = tlv_next_offset(pos, plen);
  }

  out->count = cnt;
  out->value_sum = vsum;
  out->tag_xor = txor;
  out->error_code = err;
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

/* Valid 3-record packet:
   1) tag=0x01, len=4, LE32=0x04030201
   2) tag=0x02, len=2, BE16=0x0102
   3) tag=0x05, len=3, bytes={10,20,30} -> sum=60 */
static const uint8_t pkt_valid[18] = {
  0x01U, 0x00U, 0x04U, 0x01U, 0x02U, 0x03U, 0x04U,
  0x02U, 0x00U, 0x02U, 0x01U, 0x02U,
  0x05U, 0x00U, 0x03U, 10U, 20U, 30U
};

/* Truncated packet claiming len=10 with only 2 bytes remaining */
static const uint8_t pkt_trunc[5] = {
  0x09U, 0x00U, 0x0AU, 0xAAU, 0xBBU
};

int main(void) {
  struct TlvSummary s1;
  struct TlvSummary s2;
  uint32_t digest = 0U;
  int32_t iter;
  int32_t status = 0;

  parse_tlv_stream(pkt_valid, 18, &s1);
  parse_tlv_stream(pkt_trunc, 5, &s2);

  if (s1.error_code != 0) {
    status = 1;
  }
  if (s1.count != 3) {
    status = 2;
  }
  if (s2.error_code != 2) {
    status = 3;
  }

  for (iter = 0; iter < 50000; iter = iter + 1) {
    parse_tlv_stream(pkt_valid, 18, &s1);
    digest = (digest + s1.value_sum) ^ (s1.tag_xor + (uint32_t)iter);
  }
  digest = digest ^ (uint32_t)s2.error_code;
  emit_hex32(digest);
  return status;
}
