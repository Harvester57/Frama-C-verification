#include <stdint.h>
#include <stddef.h>
#include "__fc_builtin.h"

#include "FreeRTOS.h"
#include "list.h"
#include "task.h"
#include "queue.h"
#include "timers.h"
#include "event_groups.h"
#include "stream_buffer.h"

static StaticTask_t g_worker_tcb;
static StackType_t g_worker_stack[configMINIMAL_STACK_SIZE];

static StaticQueue_t g_queue_buf;
static uint32_t g_queue_storage[8];

static StaticEventGroup_t g_event_group_buf;
static StaticStreamBuffer_t g_stream_buf;
static uint8_t g_stream_storage[32];

static StaticTimer_t g_timer_buf;
static volatile uint32_t g_timer_hits = 0;

static void worker_task(void *param) {
  (void)param;
}

static void timer_cb(TimerHandle_t t) {
  (void)t;
  g_timer_hits++;
}

/*@
  requires a <= 1000 && b <= 1000;
  assigns \nothing;
  ensures \result == a + b;
*/
static uint32_t bounded_tick_sum(uint32_t a, uint32_t b) {
  return a + b;
}

int main(void) {
  List_t list;
  ListItem_t item1, item2;
  QueueHandle_t q;
  EventGroupHandle_t eg;
  StreamBufferHandle_t sb;
  TimerHandle_t tm;
  TaskHandle_t th;
  uint32_t tx = (uint32_t)Frama_C_interval(1, 500);
  uint32_t rx = 0;
  uint8_t s_in[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  uint8_t s_out[8] = {0};
  int rc = 0;

  /* 1. List operations */
  vListInitialise(&list);
  vListInitialiseItem(&item1);
  vListInitialiseItem(&item2);
  listSET_LIST_ITEM_VALUE(&item1, (TickType_t)Frama_C_interval(1, 50));
  listSET_LIST_ITEM_VALUE(&item2, (TickType_t)Frama_C_interval(51, 100));
  vListInsert(&list, &item1);
  vListInsert(&list, &item2);
  (void)uxListRemove(&item1);
  (void)uxListRemove(&item2);

  /* 2. Static task creation + tick increment */
  th = xTaskCreateStatic(worker_task, "wrk", configMINIMAL_STACK_SIZE,
                         NULL, 1, g_worker_stack, &g_worker_tcb);
  if (th != NULL) {
    vTaskPrioritySet(th, 2);
    rc += (int)uxTaskPriorityGet(th);
  }

  /* 3. Static queue send/peek/receive */
  q = xQueueCreateStatic(8, sizeof(uint32_t), (uint8_t *)g_queue_storage, &g_queue_buf);
  if (q != NULL) {
    (void)xQueueSendToBack(q, &tx, 0);
    (void)xQueuePeek(q, &rx, 0);
    (void)xQueueReceive(q, &rx, 0);
    rc += (int)uxQueueMessagesWaiting(q);
  }

  /* 4. Static event group */
  eg = xEventGroupCreateStatic(&g_event_group_buf);
  if (eg != NULL) {
    EventBits_t b = xEventGroupSetBits(eg, 0x05U);
    b = xEventGroupClearBits(eg, 0x01U);
    rc += (int)(b & 0xFFU);
  }

  /* 5. Static stream buffer */
  sb = xStreamBufferCreateStatic(sizeof(g_stream_storage), 4,
                                 g_stream_storage, &g_stream_buf);
  if (sb != NULL) {
    size_t sent = xStreamBufferSend(sb, s_in, sizeof(s_in), 0);
    size_t recvd = xStreamBufferReceive(sb, s_out, sizeof(s_out), 0);
    rc += (int)(sent + recvd);
  }

  /* 6. Static timer */
  tm = xTimerCreateStatic("tmr", 10, pdTRUE, NULL, timer_cb, &g_timer_buf);
  if (tm != NULL) {
    (void)xTimerStart(tm, 0);
  }

  rc += (int)bounded_tick_sum(tx, rx <= 500U ? rx : 500U);
  return rc;
}
