/* b16: a ledger of accounts updated by a batch of transfer requests. The
 * request amounts come from an untrusted source and are marked tainted; the
 * account identifiers, the fee schedule and the audit counter are computed
 * by the program and must stay untainted. */
#include <stdio.h>
#include "bench.h"

#define ACCOUNTS 6
#define REQUESTS 8

struct account {
  int id;
  long balance;
  int fee_class;
};

struct request {
  int from;
  int to;
  long amount;
};

long total_balance;
long fees_collected;
int rejected;
int audit_count;
int max_id;

static void setup(struct account *acc, int n)
{
  int i, cls;
  for (i = 0; i < n; i++) {
    acc[i].id = 100 + i;
    acc[i].balance = 1000 + 250 * i;
    cls = i % 3;
    /*@ assert 0 <= cls < 3; */
    DROPIN_CHECK(0 <= cls && cls < 3);
    acc[i].fee_class = cls;
  }
}

static long fee_for(int fee_class, long amount)
{
  static const long percent[3] = {1, 2, 5};
  return amount * percent[fee_class] / 100;
}

static int transfer(struct account *acc, const struct request *rq)
{
  struct account *src = &acc[rq->from];
  struct account *dst = &acc[rq->to];
  long fee = fee_for(src->fee_class, rq->amount);
  if (rq->amount <= 0 || src->balance < rq->amount + fee)
    return 0;
  src->balance -= rq->amount + fee;
  dst->balance += rq->amount;
  fees_collected += fee;
  return 1;
}

int main(void)
{
  struct account acc[ACCOUNTS];
  struct request rq[REQUESTS];
  long amounts[REQUESTS];
  int i;

  for (i = 0; i < REQUESTS; i++) {
    amounts[i] = (long)((i * 397 + 211) % 1500) - 300;
    rq[i].from = (i * 5) % ACCOUNTS;
    rq[i].to = (i * 5 + 1 + i % 4) % ACCOUNTS;
  }
  /*@ taint amounts[0 .. 7]; */
  for (i = 0; i < REQUESTS; i++)
    rq[i].amount = amounts[i];

  setup(acc, ACCOUNTS);
  for (i = 0; i < REQUESTS; i++) {
    audit_count++;
    if (!transfer(acc, &rq[i]))
      rejected++;
  }
  for (i = 0; i < ACCOUNTS; i++) {
    total_balance += acc[i].balance;
    if (acc[i].id > max_id)
      max_id = acc[i].id;
  }
  /*@ assert total_balance + fees_collected == 9750; */
  DROPIN_CHECK(total_balance + fees_collected == 9750);
  /*@ assert 0 <= rejected <= REQUESTS; */
  DROPIN_CHECK(0 <= rejected && rejected <= REQUESTS);
  /*@ assert audit_count == REQUESTS; */
  DROPIN_CHECK(audit_count == REQUESTS);
  /*@ assert max_id == 105; */
  DROPIN_CHECK(max_id == 105);

  /*@ assert \tainted(fees_collected); */
  /*@ assert \tainted(total_balance); */
  /*@ assert !\tainted(audit_count); */
  /*@ assert !\tainted(max_id); */
  /*@ assert !\tainted(acc[2].fee_class); */

  printf("ORACLE total_balance %ld\n", total_balance);
  printf("ORACLE fees_collected %ld\n", fees_collected);
  printf("ORACLE rejected %d\n", rejected);
  printf("ORACLE audit_count %d\n", audit_count);
  printf("ORACLE max_id %d\n", max_id);
  return 0;
}
