/* b19: an inventory of items stored in an array of structs. Lookups return
 * indices and pointers into the array; unit prices and restock ratios divide
 * by a quantity field that was tested positive through the very same
 * array cell or pointer dereference, the symbolic-locations pattern. */
#include <stdio.h>
#include "bench.h"

#define ITEMS 10

struct item {
  int sku;
  int qty;
  int value;
  int reorder;
};

static struct item stock[ITEMS];

int unit_total;
int restock_ratio;
int lookups_failed;
int priced_items;
int best_sku;

static void load(void)
{
  int i;
  for (i = 0; i < ITEMS; i++) {
    stock[i].sku = 4000 + 17 * i;
    stock[i].qty = (i * 7) % 6 - 1;       /* some items are short (-1) or out (0) */
    stock[i].value = 250 + 40 * i;
    stock[i].reorder = 2 + i % 4;
  }
}

static int find(int sku)
{
  int i;
  for (i = 0; i < ITEMS; i++)
    if (stock[i].sku == sku)
      return i;
  return -1;
}

static struct item *find_ptr(int sku)
{
  int k = find(sku);
  if (k < 0)
    return NULL;
  return &stock[k];
}

static int unit_price(int k)
{
  int on_hand;
  if (stock[k].qty > 0) {
    on_hand = stock[k].qty;
    /*@ assert on_hand > 0; */
    DROPIN_CHECK(on_hand > 0);
    return stock[k].value / stock[k].qty;
  }
  return 0;
}

static int restock(const struct item *it)
{
  if (it->reorder > 0 && it->qty > 0)
    return it->reorder * 100 / it->qty;
  return it->reorder * 100;
}

int main(void)
{
  static const int wanted[6] = {4017, 4068, 4000, 4153, 4999, 4102};
  struct item *p;
  int q, k, price, best = 0;

  load();
  for (q = 0; q < 6; q++) {
    k = find(wanted[q]);
    if (k < 0) {
      lookups_failed++;
      continue;
    }
    price = unit_price(k);
    if (price > 0)
      priced_items++;
    unit_total += price;
    if (price > best) {
      best = price;
      best_sku = stock[k].sku;
    }
  }
  /*@ assert 0 <= lookups_failed <= 6; */
  DROPIN_CHECK(0 <= lookups_failed && lookups_failed <= 6);
  /*@ assert best >= 0; */
  DROPIN_CHECK(best >= 0);

  k = find(4051);
  if (k >= 0 && stock[k].qty > 0) {
    q = stock[k].qty;
    /*@ assert q >= 1; */
    DROPIN_CHECK(q >= 1);
    unit_total += stock[k].value / stock[k].qty;
  }

  p = find_ptr(4085);
  if (p != NULL) {
    restock_ratio = restock(p);
    if (p->qty > 0) {
      /*@ assert p->qty >= 1; */
      DROPIN_CHECK(p->qty >= 1);
      restock_ratio += p->value / p->qty;
    }
  }
  p = find_ptr(4102);
  if (p != NULL)
    restock_ratio += restock(p);
  if (find_ptr(4001) == NULL)
    lookups_failed++;
  /*@ assert restock_ratio > 0; */
  DROPIN_CHECK(restock_ratio > 0);
  /*@ assert priced_items <= 6; */
  DROPIN_CHECK(priced_items <= 6);

  printf("ORACLE unit_total %d\n", unit_total);
  printf("ORACLE restock_ratio %d\n", restock_ratio);
  printf("ORACLE lookups_failed %d\n", lookups_failed);
  printf("ORACLE priced_items %d\n", priced_items);
  printf("ORACLE best_sku %d\n", best_sku);
  return 0;
}
