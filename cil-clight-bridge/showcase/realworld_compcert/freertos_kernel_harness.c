/* Deterministic ISO C99 entry harness for FreeRTOS-Kernel V11.1.0 core list & port layer.
 * Pairs with verbatim /home/opam/corpus/freertos/list.c + portable stub port.c.
 * Zero __fc_builtin.h or Frama_C_* calls.
 */
#include <stdint.h>
#include <stddef.h>

#include "FreeRTOS.h"
#include "list.h"
#include "task.h"
#include "timers.h"

int main(void) {
    List_t list;
    ListItem_t item1;
    ListItem_t item2;
    ListItem_t item3;
    StaticTask_t *idle_tcb = NULL;
    StackType_t *idle_stack = NULL;
    configSTACK_DEPTH_TYPE idle_depth = 0UL;
    StaticTask_t *timer_tcb = NULL;
    StackType_t *timer_stack = NULL;
    configSTACK_DEPTH_TYPE timer_depth = 0UL;
    int rc = 0;

    vListInitialise(&list);
    vListInitialiseItem(&item1);
    vListInitialiseItem(&item2);
    vListInitialiseItem(&item3);

    listSET_LIST_ITEM_VALUE(&item1, 10U);
    listSET_LIST_ITEM_VALUE(&item2, 25U);
    listSET_LIST_ITEM_VALUE(&item3, 15U);

    vListInsert(&list, &item1);
    vListInsert(&list, &item2);
    vListInsert(&list, &item3);

    if (listCURRENT_LIST_LENGTH(&list) != 3UL) {
        rc |= 1;
    }
    if (uxListRemove(&item3) != 2UL) {
        rc |= 2;
    }
    if (uxListRemove(&item1) != 1UL) {
        rc |= 4;
    }
    if (uxListRemove(&item2) != 0UL) {
        rc |= 8;
    }

    vListInsertEnd(&list, &item1);
    if (uxListRemove(&item1) != 0UL) {
        rc |= 16;
    }

    vPortEnterCritical();
    vPortExitCritical();
    vPortYield();
    if (xPortStartScheduler() != 1L) {
        rc |= 32;
    }
    vPortEndScheduler();

    vApplicationGetIdleTaskMemory(&idle_tcb, &idle_stack, &idle_depth);
    vApplicationGetTimerTaskMemory(&timer_tcb, &timer_stack, &timer_depth);
    if (idle_depth != 64UL) {
        rc |= 64;
    }
    if (timer_depth != 64UL) {
        rc |= 128;
    }

    return rc;
}
