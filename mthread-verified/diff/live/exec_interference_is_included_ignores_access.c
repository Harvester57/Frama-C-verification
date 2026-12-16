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
  int g1;
  int g2;
  int b_obs;
} ctx_t;

static void *w1(void *arg) {
  ctx_t *c = (ctx_t *)arg;
  c->g1 = 1;
  gate_signal(&c->gate, 1);
  gate_wait(&c->gate, 2);
  c->g2 = 1;
  gate_signal(&c->gate, 3);
  return NULL;
}

static void *w2(void *arg) {
  ctx_t *c = (ctx_t *)arg;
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

int main(void) {
  ctx_t c = {0};
  gate_init(&c.gate);
  pthread_t t1, t2;
  pthread_create(&t1, NULL, w1, &c);
  pthread_create(&t2, NULL, w2, &c);
  pthread_join(t1, NULL);
  pthread_join(t2, NULL);
  gate_destroy(&c.gate);
  printf("b=%d\n", c.b_obs);
  return 0;
}
