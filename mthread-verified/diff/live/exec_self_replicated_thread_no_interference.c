#include <pthread.h>
#include <stdio.h>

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

typedef struct {
  phase_gate gate;
  int g;
  int r_inst2;
} shared_t;

typedef struct {
  shared_t *sh;
  int id;
} arg_t;

static void *worker(void *arg) {
  arg_t *a = (arg_t *)arg;
  if (a->id == 1) {
    a->sh->g = 42;
    gate_signal(&a->sh->gate, 1);
  } else {
    gate_wait(&a->sh->gate, 1);
    a->sh->r_inst2 = a->sh->g;
  }
  return NULL;
}

int main(void) {
  shared_t sh = {0};
  gate_init(&sh.gate);
  arg_t args[2] = {{&sh, 1}, {&sh, 2}};
  pthread_t ths[2];
  for (int i = 0; i < 2; i++) {
    pthread_create(&ths[i], NULL, worker, &args[i]);
  }
  for (int i = 0; i < 2; i++) {
    pthread_join(ths[i], NULL);
  }
  gate_destroy(&sh.gate);
  printf("r=%d\n", sh.r_inst2);
  return 0;
}
