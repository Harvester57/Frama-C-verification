/* b04: a bounded FIFO ring buffer used by a producer/consumer simulation.
 * The buffer is accessed only through a struct pointer; head and tail wrap
 * with a modulo by the capacity stored in the struct. */
#include <stdio.h>
#include "bench.h"

#define CAP 8

struct ring {
  int data[CAP];
  int head;
  int tail;
  int count;
  int capacity;
};

int produced;
int consumed;
int dropped;
long consumed_sum;
int max_fill;

static void ring_init(struct ring *r)
{
  r->head = 0;
  r->tail = 0;
  r->count = 0;
  r->capacity = CAP;
}

static int ring_push(struct ring *r, int v)
{
  if (r->count == r->capacity)
    return 0;
  r->data[r->tail] = v;
  r->tail = (r->tail + 1) % r->capacity;
  r->count++;
  return 1;
}

static int ring_pop(struct ring *r, int *out)
{
  if (r->count == 0)
    return 0;
  *out = r->data[r->head];
  r->head = (r->head + 1) % r->capacity;
  r->count--;
  return 1;
}

static int ring_peek_last(const struct ring *r)
{
  int idx = (r->tail + r->capacity - 1) % r->capacity;
  return r->data[idx];
}

int main(void)
{
  struct ring rb;
  struct ring *r = &rb;
  int step, burst, k, v;

  ring_init(r);
  for (step = 0; step < 40; step++) {
    burst = (step * 7) % 5;
    for (k = 0; k < burst; k++) {
      if (ring_push(r, step * 10 + k))
        produced++;
      else
        dropped++;
    }
    if (r->count > max_fill)
      max_fill = r->count;
    /*@ assert 0 <= r->count <= CAP; */
    DROPIN_CHECK(0 <= r->count && r->count <= CAP);
    /*@ assert 0 <= r->tail < CAP; */
    DROPIN_CHECK(0 <= r->tail && r->tail < CAP);
    for (k = 0; k < (step % 3 == 0 ? 2 : 1); k++) {
      if (ring_pop(r, &v)) {
        consumed++;
        consumed_sum += v;
      }
    }
  }
  if (r->count > 0) {
    v = ring_peek_last(r);
    consumed_sum += v;
  }
  while (ring_pop(r, &v)) {
    consumed++;
    consumed_sum += v;
  }
  /*@ assert rb.count == 0; */
  DROPIN_CHECK(rb.count == 0);
  /*@ assert r->capacity == CAP; */
  DROPIN_CHECK(r->capacity == CAP);
  /*@ assert produced == consumed; */
  DROPIN_CHECK(produced == consumed);

  printf("ORACLE produced %d\n", produced);
  printf("ORACLE consumed %d\n", consumed);
  printf("ORACLE dropped %d\n", dropped);
  printf("ORACLE consumed_sum %ld\n", consumed_sum);
  printf("ORACLE max_fill %d\n", max_fill);
  return 0;
}
