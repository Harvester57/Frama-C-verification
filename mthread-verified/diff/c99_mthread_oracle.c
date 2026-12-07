/* Deterministic C99 + POSIX pthreads sequentially-consistent interleaving
   oracle for Mthread_core differential testing (Part A).

   Compiles cleanly under -std=c99 -Wall -Wextra -Werror -pthread with
   gcc -O2, gcc -O0, clang -O2, clang -O0, and clang -O1 -g
   -fsanitize=address,undefined -fno-sanitize-recover=all, producing
   byte-identical output across all five builds. */

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* ========================================================================= */
/* Part 1: Real POSIX pthreads deterministic-handshake witnesses (#95-#103)  */
/* ========================================================================= */

typedef struct {
  pthread_mutex_t mu;
  pthread_cond_t cv;
  int stage;
} phase_gate;

static void gate_init(phase_gate *g) {
  pthread_mutex_init(&g->mu, NULL);
  pthread_cond_init(&g->cv, NULL);
  g->stage = 0;
}

static void gate_destroy(phase_gate *g) {
  pthread_cond_destroy(&g->cv);
  pthread_mutex_destroy(&g->mu);
}

static void gate_signal(phase_gate *g, int target) {
  pthread_mutex_lock(&g->mu);
  g->stage = target;
  pthread_cond_broadcast(&g->cv);
  pthread_mutex_unlock(&g->mu);
}

static void gate_wait(phase_gate *g, int target) {
  pthread_mutex_lock(&g->mu);
  while (g->stage < target) {
    pthread_cond_wait(&g->cv, &g->mu);
  }
  pthread_mutex_unlock(&g->mu);
}

/* Witness 1 (#95): cond == 0 locks m2, leaving m1 free for worker to write 42 */
typedef struct {
  pthread_mutex_t m1;
  pthread_mutex_t m2;
  phase_gate gate;
  int g;
} w95_ctx;

static void *w95_worker(void *arg) {
  w95_ctx *c = (w95_ctx *)arg;
  gate_wait(&c->gate, 1);
  pthread_mutex_lock(&c->m1);
  c->g = 42;
  pthread_mutex_unlock(&c->m1);
  gate_signal(&c->gate, 2);
  return NULL;
}

static int run_witness_95(void) {
  w95_ctx c;
  pthread_mutex_init(&c.m1, NULL);
  pthread_mutex_init(&c.m2, NULL);
  gate_init(&c.gate);
  c.g = 0;
  pthread_t th;
  pthread_create(&th, NULL, w95_worker, &c);
  int cond = 0;
  pthread_mutex_t *m = cond ? &c.m1 : &c.m2;
  pthread_mutex_lock(m);
  c.g = 0;
  gate_signal(&c.gate, 1);
  gate_wait(&c.gate, 2);
  int r = c.g;
  pthread_mutex_unlock(m);
  pthread_join(th, NULL);
  gate_destroy(&c.gate);
  pthread_mutex_destroy(&c.m1);
  pthread_mutex_destroy(&c.m2);
  return r;
}

/* Witness 2 (#96): cond == 1 unlocks m1; worker then locks m1 and writes 42 */
typedef struct {
  pthread_mutex_t m1;
  phase_gate gate;
  int g;
} w96_ctx;

static void *w96_worker(void *arg) {
  w96_ctx *c = (w96_ctx *)arg;
  gate_wait(&c->gate, 1);
  pthread_mutex_lock(&c->m1);
  c->g = 42;
  pthread_mutex_unlock(&c->m1);
  gate_signal(&c->gate, 2);
  return NULL;
}

static int run_witness_96(void) {
  w96_ctx c;
  pthread_mutex_init(&c.m1, NULL);
  gate_init(&c.gate);
  c.g = 0;
  pthread_t th;
  pthread_create(&th, NULL, w96_worker, &c);
  pthread_mutex_lock(&c.m1);
  int cond = 1;
  if (cond) {
    pthread_mutex_unlock(&c.m1);
  }
  c.g = 0;
  gate_signal(&c.gate, 1);
  gate_wait(&c.gate, 2);
  int r = c.g;
  pthread_join(th, NULL);
  gate_destroy(&c.gate);
  pthread_mutex_destroy(&c.m1);
  return r;
}

/* Witness 3 (#97): two concrete instances of the same worker function */
typedef struct {
  phase_gate gate;
  int g;
  int r_inst2;
} w97_shared;

typedef struct {
  w97_shared *sh;
  int id;
} w97_arg;

static void *w97_worker(void *arg) {
  w97_arg *a = (w97_arg *)arg;
  if (a->id == 1) {
    a->sh->g = 42;
    gate_signal(&a->sh->gate, 1);
  } else {
    gate_wait(&a->sh->gate, 1);
    a->sh->r_inst2 = a->sh->g;
  }
  return NULL;
}

static int run_witness_97(void) {
  w97_shared sh;
  gate_init(&sh.gate);
  sh.g = 0;
  sh.r_inst2 = 0;
  w97_arg args[2] = {{&sh, 1}, {&sh, 2}};
  pthread_t ths[2];
  for (int i = 0; i < 2; i++) {
    pthread_create(&ths[i], NULL, w97_worker, &args[i]);
  }
  for (int i = 0; i < 2; i++) {
    pthread_join(ths[i], NULL);
  }
  gate_destroy(&sh.gate);
  return sh.r_inst2;
}

/* Witness 4 (#98): w1 writes g2 = 1 after w2 sets g2 = 0 */
typedef struct {
  phase_gate gate;
  int g1;
  int g2;
  int b_obs;
} w98_ctx;

static void *w98_w1(void *arg) {
  w98_ctx *c = (w98_ctx *)arg;
  c->g1 = 1;
  gate_signal(&c->gate, 1);
  gate_wait(&c->gate, 2);
  c->g2 = 1;
  gate_signal(&c->gate, 3);
  return NULL;
}

static void *w98_w2(void *arg) {
  w98_ctx *c = (w98_ctx *)arg;
  gate_wait(&c->gate, 1);
  int a = c->g1;
  if (a == 1) {
    c->g2 = 0;
    gate_signal(&c->gate, 2);
    gate_wait(&c->gate, 3);
    c->b_obs = c->g2;
  }
  return NULL;
}

static int run_witness_98(void) {
  w98_ctx c;
  gate_init(&c.gate);
  c.g1 = 0;
  c.g2 = 0;
  c.b_obs = 0;
  pthread_t t1, t2;
  pthread_create(&t1, NULL, w98_w1, &c);
  pthread_create(&t2, NULL, w98_w2, &c);
  pthread_join(t1, NULL);
  pthread_join(t2, NULL);
  gate_destroy(&c.gate);
  return c.b_obs;
}

/* Witness 5 (#99): write-only global g overwritten by worker after main writes 1 */
typedef struct {
  phase_gate gate;
  int g;
} w99_ctx;

static void *w99_worker(void *arg) {
  w99_ctx *c = (w99_ctx *)arg;
  gate_wait(&c->gate, 1);
  c->g = 2;
  gate_signal(&c->gate, 2);
  return NULL;
}

static int run_witness_99(void) {
  w99_ctx c;
  gate_init(&c.gate);
  c.g = 0;
  pthread_t th;
  pthread_create(&th, NULL, w99_worker, &c);
  c.g = 1;
  gate_signal(&c.gate, 1);
  gate_wait(&c.gate, 2);
  int obs = c.g;
  pthread_join(th, NULL);
  gate_destroy(&c.gate);
  return obs;
}

/* Witness 6 (#100): escaped stack-local variable of main written by child thread */
typedef struct {
  phase_gate gate;
  int *ptr;
} w100_ctx;

static void *w100_worker(void *arg) {
  w100_ctx *c = (w100_ctx *)arg;
  *(c->ptr) = 42;
  gate_signal(&c->gate, 1);
  return NULL;
}

static int run_witness_100(void) {
  int local_x = 0;
  w100_ctx c;
  gate_init(&c.gate);
  c.ptr = &local_x;
  pthread_t th;
  pthread_create(&th, NULL, w100_worker, &c);
  gate_wait(&c.gate, 1);
  int r = local_x;
  pthread_join(th, NULL);
  gate_destroy(&c.gate);
  return r;
}

/* Witness 7 (#101): pointer dereference *p = 0 under m1, unlock m1, worker sets 42 */
typedef struct {
  pthread_mutex_t m1;
  phase_gate gate;
  int g1;
  int g2;
} w101_ctx;

static void *w101_worker(void *arg) {
  w101_ctx *c = (w101_ctx *)arg;
  gate_wait(&c->gate, 1);
  pthread_mutex_lock(&c->m1);
  c->g1 = 42;
  c->g2 = 42;
  pthread_mutex_unlock(&c->m1);
  gate_signal(&c->gate, 2);
  return NULL;
}

static int run_witness_101(void) {
  w101_ctx c;
  pthread_mutex_init(&c.m1, NULL);
  gate_init(&c.gate);
  c.g1 = 0;
  c.g2 = 0;
  pthread_t th;
  pthread_create(&th, NULL, w101_worker, &c);
  int cond = 1;
  int *p = cond ? &c.g1 : &c.g2;
  pthread_mutex_lock(&c.m1);
  *p = 0;
  pthread_mutex_unlock(&c.m1);
  gate_signal(&c.gate, 1);
  gate_wait(&c.gate, 2);
  int r = *p;
  pthread_join(th, NULL);
  gate_destroy(&c.gate);
  pthread_mutex_destroy(&c.m1);
  return r;
}

/* Witness 8 (#102): argument g read BEFORE take_and_lock acquires m1 */
typedef struct {
  pthread_mutex_t m1;
  phase_gate gate;
  int g;
} w102_ctx;

static void *w102_worker(void *arg) {
  w102_ctx *c = (w102_ctx *)arg;
  pthread_mutex_lock(&c->m1);
  c->g = 42;
  gate_signal(&c->gate, 1);
  gate_wait(&c->gate, 2);
  pthread_mutex_unlock(&c->m1);
  return NULL;
}

static int w102_take_and_lock(w102_ctx *c, int x) {
  gate_signal(&c->gate, 2);
  pthread_mutex_lock(&c->m1);
  return x;
}

static int run_witness_102(void) {
  w102_ctx c;
  pthread_mutex_init(&c.m1, NULL);
  gate_init(&c.gate);
  c.g = 0;
  pthread_t th;
  pthread_create(&th, NULL, w102_worker, &c);
  gate_wait(&c.gate, 1);
  /* Read c.g while worker holds m1 (unprotected read before lock!) */
  int r = w102_take_and_lock(&c, c.g);
  pthread_mutex_unlock(&c.m1);
  pthread_join(th, NULL);
  gate_destroy(&c.gate);
  pthread_mutex_destroy(&c.m1);
  return r;
}

/* Witness 9 (#103): imprecise thread start starts w1 when cond == 1 */
typedef struct {
  phase_gate gate;
  int g;
} w103_ctx;

static void *w103_w1(void *arg) {
  w103_ctx *c = (w103_ctx *)arg;
  c->g = 42;
  gate_signal(&c->gate, 1);
  return NULL;
}

static int run_witness_103(void) {
  w103_ctx c;
  gate_init(&c.gate);
  c.g = 0;
  pthread_t th;
  int cond = 1;
  if (cond) {
    pthread_create(&th, NULL, w103_w1, &c);
    gate_wait(&c.gate, 1);
    int r = c.g;
    pthread_join(th, NULL);
    gate_destroy(&c.gate);
    return r;
  }
  gate_destroy(&c.gate);
  return 0;
}

/* ========================================================================= */
/* Part 2: Deterministic SC interleaving simulator (60 structured scenarios) */
/* ========================================================================= */

#define MAX_BASES 8
#define MAX_MUTEXES 4
#define MAX_THREADS 4
#define MAX_OPS 8

typedef enum {
  OP_NOP = 0,
  OP_WRITE = 1,
  OP_READ = 2,
  OP_LOCK = 3,
  OP_UNLOCK = 4
} op_kind;

typedef struct {
  op_kind kind;
  int arg1; /* base or mutex */
  int arg2; /* value (for write) */
} step_op;

typedef struct {
  int tid;
  int len;
  step_op ops[MAX_OPS];
} thread_prog;

typedef struct {
  int mem[MAX_BASES];
  int owner[MAX_MUTEXES]; /* -1 = unlocked, else thread index */
  int pc[MAX_THREADS];
  int last_read[MAX_THREADS];
} sim_state;

static int sim_try_step(sim_state *st, const thread_prog *progs, int t_idx) {
  int p = st->pc[t_idx];
  if (p >= progs[t_idx].len) return 0;
  step_op op = progs[t_idx].ops[p];
  switch (op.kind) {
    case OP_NOP:
      st->pc[t_idx]++;
      return 1;
    case OP_WRITE:
      st->mem[op.arg1] = op.arg2;
      st->pc[t_idx]++;
      return 1;
    case OP_READ:
      st->last_read[t_idx] = st->mem[op.arg1];
      st->pc[t_idx]++;
      return 1;
    case OP_LOCK:
      if (st->owner[op.arg1] != -1) return 0; /* blocked */
      st->owner[op.arg1] = t_idx;
      st->pc[t_idx]++;
      return 1;
    case OP_UNLOCK:
      if (st->owner[op.arg1] == t_idx) {
        st->owner[op.arg1] = -1;
      }
      st->pc[t_idx]++;
      return 1;
  }
  return 0;
}

static uint32_t lcg_next(uint32_t *state) {
  *state = (*state * 1103515245u + 12345u) & 0x7fffffffu;
  return *state;
}

static void run_interleaving_scenarios(void) {
  uint32_t rng = 0x13572468u;
  for (int sc = 0; sc < 60; sc++) {
    int n_threads = 2 + (sc % 2);
    int use_lock = (sc % 3 == 0);
    int replicated = (sc % 5 == 0);
    thread_prog progs[MAX_THREADS];
    memset(progs, 0, sizeof(progs));

    for (int t = 0; t < n_threads; t++) {
      progs[t].tid = replicated ? 2 : (t + 1);
      int b = (sc + t) % 2;
      int m = use_lock ? 1 : (1 + (t % 2));
      int val = (sc * 7 + t * 13 + 5) % 97;
      int k = 0;
      if (use_lock || (sc % 4 == 1)) {
        progs[t].ops[k++] = (step_op){OP_LOCK, m, 0};
      }
      progs[t].ops[k++] = (step_op){OP_WRITE, b, val};
      progs[t].ops[k++] = (step_op){OP_READ, b, 0};
      if (use_lock || (sc % 4 == 1)) {
        progs[t].ops[k++] = (step_op){OP_UNLOCK, m, 0};
      }
      progs[t].ops[k++] = (step_op){OP_READ, 0, 0};
      progs[t].len = k;
    }

    int min_r0 = 999999, max_r0 = -999999;
    int min_m0 = 999999, max_m0 = -999999;
    int total_steps = 0;
    for (int sched = 0; sched < 16; sched++) {
      sim_state st;
      memset(&st, 0, sizeof(st));
      for (int m = 0; m < MAX_MUTEXES; m++) st.owner[m] = -1;
      for (int guard = 0; guard < 64; guard++) {
        int done = 1;
        for (int t = 0; t < n_threads; t++) {
          if (st.pc[t] < progs[t].len) done = 0;
        }
        if (done) break;
        int start = (int)(lcg_next(&rng) % (uint32_t)n_threads);
        int stepped = 0;
        for (int off = 0; off < n_threads; off++) {
          int cand = (start + off) % n_threads;
          if (sim_try_step(&st, progs, cand)) {
            total_steps++;
            stepped = 1;
            break;
          }
        }
        if (!stepped) break;
      }
      if (st.last_read[0] < min_r0) min_r0 = st.last_read[0];
      if (st.last_read[0] > max_r0) max_r0 = st.last_read[0];
      if (st.mem[0] < min_m0) min_m0 = st.mem[0];
      if (st.mem[0] > max_m0) max_m0 = st.mem[0];
    }
    printf("SCENARIO id=%d threads=%d lock=%d rep=%d steps=%d r0=[%d,%d] m0=[%d,%d]\n",
           sc, n_threads, use_lock, replicated, total_steps,
           min_r0, max_r0, min_m0, max_m0);
  }
}

int main(void) {
  printf("WITNESS live_weak_update_strong_lock_suspend expected_violating=42 observed=%d\n",
         run_witness_95());
  printf("WITNESS live_unlock_error_keeps_locked expected_violating=42 observed=%d\n",
         run_witness_96());
  printf("WITNESS live_self_replicated_thread_no_interference expected_violating=42 observed=%d\n",
         run_witness_97());
  printf("WITNESS live_interference_is_included_ignores_access expected_violating=1 observed=%d\n",
         run_witness_98());
  printf("WITNESS live_write_only_shared_var_dropped expected_violating=2 observed=%d\n",
         run_witness_99());
  printf("WITNESS live_local_stack_ptr_shared_ignored expected_violating=42 observed=%d\n",
         run_witness_100());
  printf("WITNESS live_unlock_missing_domain_interference_injection expected_violating=42 observed=%d\n",
         run_witness_101());
  printf("WITNESS live_cfg_context_state_after_hides_call_arg_race expected_violating=42 observed=%d\n",
         run_witness_102());
  printf("WITNESS live_imprecise_thread_create_start_ignored expected_violating=42 observed=%d\n",
         run_witness_103());
  run_interleaving_scenarios();
  return 0;
}
