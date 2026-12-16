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
  pthread_mutex_t m1;
  phase_gate gate;
  int g;
} ctx_t;

static void *worker(void *arg) {
  ctx_t *c = (ctx_t *)arg;
  pthread_mutex_lock(&c->m1);
  c->g = 42;
  gate_signal(&c->gate, 1);
  gate_wait(&c->gate, 2);
  pthread_mutex_unlock(&c->m1);
  return NULL;
}

static int take_and_lock(ctx_t *c, int x) {
  gate_signal(&c->gate, 2);
  pthread_mutex_lock(&c->m1);
  return x;
}

int main(void) {
  ctx_t c = {0};
  pthread_mutex_init(&c.m1, NULL);
  gate_init(&c.gate);
  pthread_t th;
  pthread_create(&th, NULL, worker, &c);
  gate_wait(&c.gate, 1);
  int r = take_and_lock(&c, c.g);
  pthread_mutex_unlock(&c.m1);
  pthread_join(th, NULL);
  gate_destroy(&c.gate);
  pthread_mutex_destroy(&c.m1);
  printf("r=%d\n", r);
  return 0;
}
