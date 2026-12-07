/* b10: a small stack-based bytecode interpreter with registers, a
 * conditional jump and guarded division. Division and modulo read their
 * operands in place on the stack and only execute when the top cell is
 * strictly positive, a fact known about the stack cell, not a variable. */
#include <stdio.h>
#include "bench.h"

enum op { PUSH, LOAD, STORE, ADD, SUB, MUL, DIV, MOD, JNZ, HALT };

#define STACK 16
#define REGS 4

struct vm {
  int stack[STACK];
  int reg[REGS];
  int sp;
  int pc;
  int steps;
  int running;
};

struct insn {
  enum op op;
  int arg;
};

int result_acc;
int vm_steps;
int div_count;
int skipped_divs;

/* r0 = 0; for (r1 = 6; r1 != 0; r1--)
 *   r0 = r0 + 100 / r1 + 100 % r1 - r1 * 2 + (r1 - 3 > 0 ? 1 / (r1 - 3) : 0);
 */
static const struct insn program[] = {
    {PUSH, 0},   {STORE, 0}, {PUSH, 6},  {STORE, 1},             /* 0-3   */
    {LOAD, 0},   {PUSH, 100}, {LOAD, 1}, {DIV, 0},   {ADD, 0},   /* 4-8   */
    {PUSH, 100}, {LOAD, 1},  {MOD, 0},   {ADD, 0},               /* 9-12  */
    {LOAD, 1},   {PUSH, 2},  {MUL, 0},   {SUB, 0},               /* 13-16 */
    {PUSH, 1},   {LOAD, 1},  {PUSH, 3},  {SUB, 0},   {DIV, 0},   /* 17-21 */
    {ADD, 0},    {STORE, 0},                                     /* 22-23 */
    {LOAD, 1},   {PUSH, 1},  {SUB, 0},   {STORE, 1},             /* 24-27 */
    {LOAD, 1},   {JNZ, 4},   {HALT, 0}};                         /* 28-30 */

static void push(struct vm *m, int v) { m->stack[m->sp++] = v; }

static int pop(struct vm *m) { return m->stack[--m->sp]; }

static void arith(struct vm *m, enum op op)
{
  int b = pop(m);
  int a = pop(m);
  if (op == ADD)
    push(m, a + b);
  else if (op == SUB)
    push(m, a - b);
  else
    push(m, a * b);
}

/* Division by the top of the stack, read in place. */
static void divide(struct vm *m, enum op op)
{
  int r = 0, divisor;
  if (m->stack[m->sp - 1] > 0) {
    divisor = m->stack[m->sp - 1];
    /*@ assert divisor > 0; */
    DROPIN_CHECK(divisor > 0);
    if (op == DIV)
      r = m->stack[m->sp - 2] / m->stack[m->sp - 1];
    else
      r = m->stack[m->sp - 2] % m->stack[m->sp - 1];
    div_count++;
  } else {
    skipped_divs++;
  }
  m->sp -= 2;
  push(m, r);
}

static void run(struct vm *m, const struct insn *code)
{
  m->sp = 0;
  m->pc = 0;
  m->steps = 0;
  m->running = 1;
  while (m->running) {
    const struct insn *in = &code[m->pc++];
    m->steps++;
    switch (in->op) {
    case PUSH: push(m, in->arg); break;
    case LOAD: push(m, m->reg[in->arg]); break;
    case STORE: m->reg[in->arg] = pop(m); break;
    case ADD:
    case SUB:
    case MUL: arith(m, in->op); break;
    case DIV:
    case MOD: divide(m, in->op); break;
    case JNZ:
      if (pop(m) != 0)
        m->pc = in->arg;
      break;
    case HALT: m->running = 0; break;
    }
  }
}

int main(void)
{
  struct vm m;
  run(&m, program);
  /*@ assert m.running == 0; */
  DROPIN_CHECK(m.running == 0);
  result_acc = m.reg[0];
  vm_steps = m.steps;
  /*@ assert m.sp == 0; */
  DROPIN_CHECK(m.sp == 0);
  /*@ assert m.reg[1] == 0; */
  DROPIN_CHECK(m.reg[1] == 0);
  /*@ assert div_count + skipped_divs == 18; */
  DROPIN_CHECK(div_count + skipped_divs == 18);
  /*@ assert result_acc == 208; */
  DROPIN_CHECK(result_acc == 208);
  /*@ assert vm_steps > 0; */
  DROPIN_CHECK(vm_steps > 0);

  printf("ORACLE result_acc %d\n", result_acc);
  printf("ORACLE vm_steps %d\n", vm_steps);
  printf("ORACLE div_count %d\n", div_count);
  printf("ORACLE skipped_divs %d\n", skipped_divs);
  return 0;
}
