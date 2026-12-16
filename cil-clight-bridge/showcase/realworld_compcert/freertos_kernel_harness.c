/* Deterministic ISO C99 entry harness for FreeRTOS-Kernel V11.1.0 core IPC.
 * Pairs with verbatim /home/opam/corpus/freertos/*.c TUs + portable stub.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stdint.h>
#include <stddef.h>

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
static uint32_t g_timer_hits = 0U;

static void worker_task(void *param) {
    (void)param;
}

static void timer_cb(TimerHandle_t t) {
    (void)t;
    g_timer_hits++;
}

int main(void) {
    List_t list;
    ListItem_t item1;
    ListItem_t item2;
    QueueHandle_t q;
    EventGroupHandle_t eg;
    StreamBufferHandle_t sb;
    TimerHandle_t tm;
    TaskHandle_t th;
    uint32_t tx = 42U;
    uint32_t rx = 0U;
    uint8_t s_in[8] = { 1U, 2U, 3U, 4U, 5U, 6U, 7U, 8U };
    uint8_t s_out[8] = { 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U };
    char tname[4] = { 'w', 'r', 'k', '\0' };
    char tmname[4] = { 't', 'm', 'r', '\0' };
    int rc = 0;

    vListInitialise(&list);
    vListInitialiseItem(&item1);
    vListInitialiseItem(&item2);
    listSET_LIST_ITEM_VALUE(&item1, (TickType_t)10U);
    listSET_LIST_ITEM_VALUE(&item2, (TickType_t)25U);
    vListInsert(&list, &item1);
    vListInsert(&list, &item2);
    if (uxListRemove(&item1) != 1U) {
        rc |= 1;
    }
    if (uxListRemove(&item2) != 0U) {
        rc |= 2;
    }

    th = xTaskCreateStatic(worker_task, tname, configMINIMAL_STACK_SIZE,
                           NULL, 1U, g_worker_stack, &g_worker_tcb);
    if (th != NULL) {
        vTaskPrioritySet(th, 2U);
        if (uxTaskPriorityGet(th) != 2U) {
            rc |= 4;
        }
    }

    q = xQueueCreateStatic(8U, (UBaseType_t)sizeof(uint32_t),
                           (uint8_t *)g_queue_storage, &g_queue_buf);
    if (q != NULL) {
        (void)xQueueSendToBack(q, &tx, 0U);
        (void)xQueuePeek(q, &rx, 0U);
        (void)xQueueReceive(q, &rx, 0U);
        if (rx != 42U) {
            rc |= 8;
        }
        if (uxQueueMessagesWaiting(q) != 0U) {
            rc |= 8;
        }
    }

    eg = xEventGroupCreateStatic(&g_event_group_buf);
    if (eg != NULL) {
        EventBits_t b = xEventGroupSetBits(eg, 0x05U);
        b = xEventGroupClearBits(eg, 0x01U);
        if ((b & 0x05U) == 0U) {
            rc |= 16;
        }
    }

    sb = xStreamBufferCreateStatic(sizeof(g_stream_storage), 4U,
                                   g_stream_storage, &g_stream_buf);
    if (sb != NULL) {
        size_t sent = xStreamBufferSend(sb, s_in, sizeof(s_in), 0U);
        size_t recvd = xStreamBufferReceive(sb, s_out, sizeof(s_out), 0U);
        if (sent != sizeof(s_in)) {
            rc |= 32;
        }
        if (recvd != sizeof(s_out)) {
            rc |= 32;
        }
    }

    tm = xTimerCreateStatic(tmname, 10U, pdTRUE, NULL, timer_cb, &g_timer_buf);
    if (tm != NULL) {
        (void)xTimerStart(tm, 0U);
    }
    return rc;
}
