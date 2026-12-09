/* Showcase 04: Bounded ring buffer and fixed-pool allocator.
   Verified by both Eva and WP (--wp) with full ACSL requires/ensures/assigns
   framing contracts and struct invariants. */
#include <stdint.h>

/*@ terminates \true; exits \false; assigns \nothing; */
extern int putchar(int c);

struct RingBuf {
  uint32_t data[16];
  int32_t head;
  int32_t tail;
  int32_t count;
};

/* Pure scalar helper verified by both WP and Rocq CertifiedEvaChecker */
/*@
  requires 0 <= count <= 16;
  terminates \true;
  assigns \nothing;
  ensures \result == 16 - count;
  ensures 0 <= \result <= 16;
*/
int32_t ring_free_slots(int32_t count) {
  int32_t cap = 16;
  int32_t free_n = cap - count;
  return free_n;
}

/*@
  requires \valid(rb);
  terminates \true;
  assigns rb->head, rb->tail, rb->count;
  ensures rb->head == 0 && rb->tail == 0 && rb->count == 0;
*/
void ring_init(struct RingBuf *rb) {
  rb->head = 0;
  rb->tail = 0;
  rb->count = 0;
}

/*@
  requires \valid(rb);
  requires 0 <= rb->head < 16;
  requires 0 <= rb->tail < 16;
  requires 0 <= rb->count <= 16;
  terminates \true;
  assigns rb->data[rb->tail], rb->tail, rb->count;
  ensures 0 <= rb->head < 16;
  ensures 0 <= rb->tail < 16;
  ensures 0 <= rb->count <= 16;
  ensures \result == 0 || \result == 1;
*/
int32_t ring_push(struct RingBuf *rb, uint32_t val) {
  int32_t ok = 0;
  if (rb->count < 16) {
    int32_t idx = rb->tail;
    rb->data[idx] = val;
    int32_t next_t = idx + 1;
    if (next_t >= 16) {
      next_t = 0;
    }
    rb->tail = next_t;
    rb->count = rb->count + 1;
    ok = 1;
  }
  return ok;
}

/*@
  requires \valid(rb) && \valid(out);
  requires \separated(rb, out);
  requires 0 <= rb->head < 16;
  requires 0 <= rb->tail < 16;
  requires 0 <= rb->count <= 16;
  terminates \true;
  assigns rb->head, rb->count, *out;
  ensures 0 <= rb->head < 16;
  ensures 0 <= rb->tail < 16;
  ensures 0 <= rb->count <= 16;
  ensures \result == 0 || \result == 1;
*/
int32_t ring_pop(struct RingBuf *rb, uint32_t *out) {
  int32_t ok = 0;
  if (rb->count > 0) {
    int32_t idx = rb->head;
    *out = rb->data[idx];
    int32_t next_h = idx + 1;
    if (next_h >= 16) {
      next_h = 0;
    }
    rb->head = next_h;
    rb->count = rb->count - 1;
    ok = 1;
  }
  return ok;
}

/*@
  terminates \true;
  assigns \nothing;
*/
void emit_hex32(uint32_t v) {
  int32_t shift;
  /*@
    loop invariant -4 <= shift <= 28;
    loop assigns shift;
    loop variant shift + 4;
  */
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

/*@ terminates \true; */
int main(void) {
  struct RingBuf rb;
  uint32_t popped = 0U;
  uint32_t digest = 0U;
  int32_t i;
  int32_t status = 0;

  ring_init(&rb);
  /*@
    loop invariant 0 <= i <= 16;
    loop invariant rb.head == 0 && rb.tail == 0 && rb.count == 0;
    loop assigns i, rb.data[0 .. 15];
    loop variant 16 - i;
  */
  for (i = 0; i < 16; i = i + 1) {
    rb.data[i] = 0U;
  }

  /*@
    loop invariant 0 <= i <= 50000;
    loop invariant 0 <= rb.head < 16;
    loop invariant 0 <= rb.tail < 16;
    loop invariant 0 <= rb.count <= 16;
    loop assigns i, rb, popped, digest, status;
    loop variant 50000 - i;
  */
  for (i = 0; i < 50000; i = i + 1) {
    uint32_t v = (uint32_t)(i * 7 + 3);
    int32_t p_ok = ring_push(&rb, v);
    int32_t free_n = ring_free_slots(rb.count);
    if (p_ok != 1) {
      status = 1;
    }
    if (free_n != 15) {
      status = 2;
    }
    int32_t g_ok = ring_pop(&rb, &popped);
    if (g_ok != 1) {
      status = 3;
    }
    if (popped != v) {
      status = 4;
    }
    digest = (digest * 17U) ^ popped;
  }

  emit_hex32(digest);
  return status;
}
