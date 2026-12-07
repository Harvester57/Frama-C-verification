/* Shared helpers for the drop-in benchmark corpus.
 *
 * DROPIN_CHECK(c) re-checks, at run time, the C expression of the ACSL
 * assertion that immediately precedes it, so that every assertion of the
 * corpus is known to hold on the concrete execution. Under Frama-C the
 * check is compiled away and only the ACSL assertion remains.
 */
#ifndef DROPIN_BENCH_H
#define DROPIN_BENCH_H

#include <stdio.h>
#include <stdlib.h>

#ifdef __FRAMAC__
#define DROPIN_CHECK(c) ((void)0)
#else
#define DROPIN_CHECK(c)                                                    \
  ((c) ? (void)0                                                           \
       : (fprintf(stderr, "CHECK FAILED %s:%d\n", __FILE__, __LINE__),     \
          abort()))
#endif

#endif /* DROPIN_BENCH_H */
