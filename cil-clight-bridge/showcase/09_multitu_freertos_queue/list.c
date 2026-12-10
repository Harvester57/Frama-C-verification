/* TU 1: FreeRTOS-style circular sentinel doubly-linked list (list.c). */
#include "freertos_queue.h"

void vListInitialise(struct List *list) {
  list->index = &list->end_marker;
  list->end_marker.item_value = 0xFFFFFFFFU;
  list->end_marker.next = &list->end_marker;
  list->end_marker.prev = &list->end_marker;
  list->end_marker.owner_id = 0U;
  list->num_items = 0U;
}

void vListInitialiseItem(struct ListItem *item, uint32_t value, uint32_t owner_id) {
  item->item_value = value;
  item->next = (struct ListItem *)0;
  item->prev = (struct ListItem *)0;
  item->owner_id = owner_id;
}

void vListInsertEnd(struct List *list, struct ListItem *new_item) {
  struct ListItem *index = list->index;
  new_item->next = index;
  new_item->prev = index->prev;
  index->prev->next = new_item;
  index->prev = new_item;
  list->num_items = list->num_items + 1U;
}

void vListInsertSorted(struct List *list, struct ListItem *new_item) {
  struct ListItem *iter = &list->end_marker;
  uint32_t val = new_item->item_value;
  uint32_t steps = 0U;
  if (val == 0xFFFFFFFFU) {
    iter = list->end_marker.prev;
  } else {
    while (steps < list->num_items) {
      struct ListItem *nxt = iter->next;
      if (nxt->item_value > val) {
        break;
      }
      iter = nxt;
      steps = steps + 1U;
    }
  }
  new_item->next = iter->next;
  new_item->next->prev = new_item;
  new_item->prev = iter;
  iter->next = new_item;
  list->num_items = list->num_items + 1U;
}

uint32_t uxListRemove(struct List *list, struct ListItem *item) {
  item->next->prev = item->prev;
  item->prev->next = item->next;
  if (list->index == item) {
    list->index = item->prev;
  }
  item->next = (struct ListItem *)0;
  item->prev = (struct ListItem *)0;
  if (list->num_items > 0U) {
    list->num_items = list->num_items - 1U;
  }
  return list->num_items;
}
