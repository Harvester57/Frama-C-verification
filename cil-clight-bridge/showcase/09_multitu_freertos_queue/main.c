/* TU 3: Deterministic Multi-TU FreeRTOS list + queue verification harness (main.c). */
#include "freertos_queue.h"

/*@ assigns \nothing; */
extern int putchar(int c);

static uint32_t fnv1a_step(uint32_t h, uint32_t v) {
  uint32_t i;
  for (i = 0U; i < 4U; i = i + 1U) {
    uint32_t byte_val = (v >> (i * 8U)) & 0xFFU;
    h = (h ^ byte_val) * 16777619U;
  }
  return h;
}

static void print_hex32(uint32_t v) {
  int32_t shift;
  for (shift = 28; shift >= 0; shift = shift - 4) {
    uint32_t nib = (v >> (uint32_t)shift) & 0xFU;
    int ch;
    if (nib < 10U) {
      ch = (int)('0' + nib);
    } else {
      ch = (int)('a' + (nib - 10U));
    }
    putchar(ch);
  }
  putchar('\n');
}

int main(void) {
  struct Queue q;
  struct ListItem w0;
  struct ListItem w1;
  struct ListItem w2;
  struct ListItem w3;
  uint32_t h = 2166136261U;
  uint32_t i;
  uint32_t val = 0U;
  uint32_t woken;
  int32_t ok;

  xQueueInit(&q, 8U);

  /* Register sorted RX waiters (priorities 30, 10, 20) and one TX waiter */
  vListInitialiseItem(&w0, 30U, 101U);
  vListInitialiseItem(&w1, 10U, 102U);
  vListInitialiseItem(&w2, 20U, 103U);
  vListInitialiseItem(&w3, 5U, 201U);

  xQueueRegisterWaiter(&q, &w0, 1);
  xQueueRegisterWaiter(&q, &w1, 1);
  xQueueRegisterWaiter(&q, &w2, 1);
  xQueueRegisterWaiter(&q, &w3, 0);

  /* Wake RX waiters in strict ascending priority order (102, 103, 101) */
  for (i = 0U; i < 3U; i = i + 1U) {
    woken = xQueueWakeNextWaiter(&q, 1);
    h = fnv1a_step(h, woken);
  }
  woken = xQueueWakeNextWaiter(&q, 0);
  h = fnv1a_step(h, woken);

  /* Fill queue beyond capacity (8 accepted, 2 rejected) */
  for (i = 0U; i < 10U; i = i + 1U) {
    ok = xQueueSendToBack(&q, 0x1000U + i * 17U);
    h = fnv1a_step(h, (uint32_t)ok);
  }
  h = fnv1a_step(h, uxQueueMessagesWaiting(&q));

  ok = xQueuePeek(&q, &val);
  if (ok != 0) {
    h = fnv1a_step(h, val);
  }

  /* Drain 4 items, push 4 more (wrap-around), drain all 8 */
  for (i = 0U; i < 4U; i = i + 1U) {
    ok = xQueueReceive(&q, &val);
    if (ok != 0) {
      h = fnv1a_step(h, val);
    }
  }
  for (i = 0U; i < 4U; i = i + 1U) {
    ok = xQueueSendToBack(&q, 0x2000U + i * 31U);
    h = fnv1a_step(h, (uint32_t)ok);
  }
  for (i = 0U; i < 9U; i = i + 1U) {
    ok = xQueueReceive(&q, &val);
    h = fnv1a_step(h, (uint32_t)ok);
    if (ok != 0) {
      h = fnv1a_step(h, val);
    }
  }

  h = fnv1a_step(h, g_queue_ops);
  print_hex32(h);
  return 0;
}
