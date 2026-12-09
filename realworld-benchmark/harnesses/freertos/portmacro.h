#ifndef PORTMACRO_H
#define PORTMACRO_H

#include <stdint.h>
#include <stddef.h>

#define portCHAR          char
#define portFLOAT         float
#define portDOUBLE        double
#define portLONG          long
#define portSHORT         short
#define portSTACK_TYPE    uintptr_t
#define portBASE_TYPE     long

typedef portSTACK_TYPE    StackType_t;
typedef long              BaseType_t;
typedef unsigned long     UBaseType_t;
typedef uint32_t          TickType_t;

#define portMAX_DELAY     ( ( TickType_t ) 0xffffffffUL )

#define portSTACK_GROWTH  ( -1 )
#define portTICK_PERIOD_MS ( ( TickType_t ) 1 )
#define portBYTE_ALIGNMENT 8
#define portBYTE_ALIGNMENT_MASK ( 0x0007 )

extern volatile UBaseType_t uxCriticalNesting;

void vPortEnterCritical( void );
void vPortExitCritical( void );
void vPortYield( void );

#define portENTER_CRITICAL()      vPortEnterCritical()
#define portEXIT_CRITICAL()       vPortExitCritical()
#define portDISABLE_INTERRUPTS()  do { uxCriticalNesting++; } while( 0 )
#define portENABLE_INTERRUPTS()   do { if( uxCriticalNesting > 0 ) uxCriticalNesting--; } while( 0 )
#define portYIELD()               vPortYield()
#define portYIELD_WITHIN_API()    vPortYield()
#define portYIELD_FROM_ISR( x )   do { ( void ) ( x ); } while( 0 )

#define portSET_INTERRUPT_MASK_FROM_ISR()         0U
#define portCLEAR_INTERRUPT_MASK_FROM_ISR( x )    do { ( void ) ( x ); } while( 0 )
#define portNOP()                                 do { } while( 0 )

#define portTASK_FUNCTION_PROTO( vFunction, pvParameters ) void vFunction( void * pvParameters )
#define portTASK_FUNCTION( vFunction, pvParameters )       void vFunction( void * pvParameters )

#define portMEMORY_BARRIER() do { } while( 0 )

#endif /* PORTMACRO_H */
