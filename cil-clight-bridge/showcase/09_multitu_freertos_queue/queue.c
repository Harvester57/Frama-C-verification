/* TU 2: FreeRTOS-style bounded fixed-capacity FIFO queue (queue.c). */
#include "freertos_queue.h"

uint32_t g_queue_ops = 0U;

void xQueueInit(struct Queue *q, uint32_t cap) {
  uint32_t i;
  uint32_t bounded = cap;
  if (bounded == 0U) {
    bounded = QUEUE_CAPACITY;
  }
  if (bounded > QUEUE_CAPACITY) {
    bounded = QUEUE_CAPACITY;
  }
  for (i = 0U; i < QUEUE_CAPACITY; i = i + 1U) {
    q->storage[i] = 0U;
  }
  q->head = 0U;
  q->tail = 0U;
  q->count = 0U;
  q->capacity = bounded;
  vListInitialise(&q->rx_wait_list);
  vListInitialise(&q->tx_wait_list);
}

int32_t xQueueSendToBack(struct Queue *q, uint32_t item) {
  if (q->count >= q->capacity) {
    return 0;
  }
  q->storage[q->tail] = item;
  q->tail = q->tail + 1U;
  if (q->tail >= q->capacity) {
    q->tail = 0U;
  }
  q->count = q->count + 1U;
  g_queue_ops = g_queue_ops + 1U;
  return 1;
}

int32_t xQueueReceive(struct Queue *q, uint32_t *out_item) {
  if (q->count == 0U) {
    return 0;
  }
  *out_item = q->storage[q->head];
  q->head = q->head + 1U;
  if (q->head >= q->capacity) {
    q->head = 0U;
  }
  q->count = q->count - 1U;
  g_queue_ops = g_queue_ops + 1U;
  return 1;
}

int32_t xQueuePeek(const struct Queue *q, uint32_t *out_item) {
  if (q->count == 0U) {
    return 0;
  }
  *out_item = q->storage[q->head];
  return 1;
}

uint32_t uxQueueMessagesWaiting(const struct Queue *q) {
  return q->count;
}

void xQueueRegisterWaiter(struct Queue *q, struct ListItem *waiter, int32_t is_rx) {
  if (is_rx != 0) {
    vListInsertSorted(&q->rx_wait_list, waiter);
  } else {
    vListInsertEnd(&q->tx_wait_list, waiter);
  }
}

uint32_t xQueueWakeNextWaiter(struct Queue *q, int32_t is_rx) {
  struct List *wl;
  struct ListItem *first;
  uint32_t owner;
  if (is_rx != 0) {
    wl = &q->rx_wait_list;
  } else {
    wl = &q->tx_wait_list;
  }
  if (wl->num_items == 0U) {
    return 0U;
  }
  first = wl->end_marker.next;
  owner = first->owner_id;
  uxListRemove(wl, first);
  return owner;
}
