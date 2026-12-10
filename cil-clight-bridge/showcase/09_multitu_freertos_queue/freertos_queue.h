/* Showcase 09 (Multi-TU): FreeRTOS-style doubly-linked list + bounded FIFO queue.
   Shared header defining cross-TU structs, globals, and extern prototypes. */
#ifndef FC_CERTC_FREERTOS_QUEUE_H
#define FC_CERTC_FREERTOS_QUEUE_H

#include <stdint.h>

#define QUEUE_CAPACITY 16U

struct ListItem {
  uint32_t item_value;
  struct ListItem *next;
  struct ListItem *prev;
  uint32_t owner_id;
};

struct List {
  uint32_t num_items;
  struct ListItem *index;
  struct ListItem end_marker;
};

struct Queue {
  uint32_t storage[QUEUE_CAPACITY];
  uint32_t head;
  uint32_t tail;
  uint32_t count;
  uint32_t capacity;
  struct List rx_wait_list;
  struct List tx_wait_list;
};

extern uint32_t g_queue_ops;

/* list.c exports */
extern void vListInitialise(struct List *list);
extern void vListInitialiseItem(struct ListItem *item, uint32_t value, uint32_t owner_id);
extern void vListInsertEnd(struct List *list, struct ListItem *new_item);
extern void vListInsertSorted(struct List *list, struct ListItem *new_item);
extern uint32_t uxListRemove(struct List *list, struct ListItem *item);

/* queue.c exports */
extern void xQueueInit(struct Queue *q, uint32_t cap);
extern int32_t xQueueSendToBack(struct Queue *q, uint32_t item);
extern int32_t xQueueReceive(struct Queue *q, uint32_t *out_item);
extern int32_t xQueuePeek(const struct Queue *q, uint32_t *out_item);
extern uint32_t uxQueueMessagesWaiting(const struct Queue *q);
extern void xQueueRegisterWaiter(struct Queue *q, struct ListItem *waiter, int32_t is_rx);
extern uint32_t xQueueWakeNextWaiter(struct Queue *q, int32_t is_rx);

#endif
