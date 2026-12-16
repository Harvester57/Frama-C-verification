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
} ctx_t;

static void *worker(void *arg) {
  ctx_t *c = (ctx_t *)arg;
  gate_wait(&c->gate, 1);
  c->g = 2;
  gate_signal(&c->gate, 2);
  return NULL;
}

int main(void) {
  ctx_t c = {0};
  gate_init(&c.gate);
  pthread_t th;
  pthread_create(&th, NULL, worker, &c);
  c.g = 1;
  gate_signal(&c.gate, 1);
  gate_wait(&c.gate, 2);
  int obs = c.g;
  pthread_join(th, NULL);
  gate_destroy(&c.gate);
  printf("g=%d\n", obs);
  return 0;
}
