/* Benchmark 18 (showcase 04): Ring buffer contracts from cil-clight-bridge/showcase/04_ring_buffer_pool/ring_buffer.c. */
#include <stdint.h>

struct RingBuf {
  uint32_t data[16];
  int32_t head;
  int32_t tail;
  int32_t count;
};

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
