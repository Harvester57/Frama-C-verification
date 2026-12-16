/*
 * c99_term_oracle.c
 *
 * Self-contained ISO C99 runtime iteration-count and non-termination oracle
 * for GaugesTerm_core (gauges-term-verified/).
 *
 * Contract:
 *   - Compiles cleanly under gcc and clang at -O0 and -O2 with:
 *       -std=c99 -Wall -Wextra -Werror
 *     and under ASan + UBSan (-O1 -g -fsanitize=address,undefined
 *     -fno-sanitize-recover=all) with zero sanitizer findings.
 *   - All four compiler/optimization builds (and the sanitizer build) must
 *     produce byte-identical stdout.
 *   - Record formats:
 *       TERM id=<id> cat=<cat> param=<p> iters=<k> bound=<M> variant_ok=<0|1> checksum=<c>
 *       NESTED id=<id> bounds=<b0,b1,...> steps=<n> trace=<c0:c1,...>
 *       NONTERM id=<id> cat=<cat> steps=<s_cap> exceeded=<0|1>
 *       SUMMARY term_records=<n> nested_records=<n> nonterm_controls=<n> variant_checks=<n>
 */

#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define MAX_STEPS 10000

/* Track global counts for self-check summary. */
static int g_term_records = 0;
static int g_nested_records = 0;
static int g_nonterm_controls = 0;
static long long g_variant_checks = 0;

/*
 * Check verified ACSL loop variant `M - k` on iteration `k` (0-indexed):
 *   - On every iteration before stepping: `M - k >= 0`
 *   - Stepping from `k` to `k + 1`: `(M - (k + 1)) < (M - k)`
 *   - After exiting with total `iters = k`: `0 <= k <= M` and `M - k >= 0`.
 */
static int check_variant_step(long long bound, long long k) {
    long long v_before = bound - k;
    long long v_after = bound - (k + 1);
    g_variant_checks++;
    if (v_before < 0) {
        return 0;
    }
    if (!(v_after < v_before)) {
        return 0;
    }
    return 1;
}

static void emit_term(const char *id, const char *cat, long long param,
                      long long iters, long long bound, int variant_ok,
                      long long checksum) {
    int ok = variant_ok;
    if (iters < 0 || iters > bound || (bound - iters) < 0) {
        ok = 0;
    }
    printf("TERM id=%s cat=%s param=%lld iters=%lld bound=%lld variant_ok=%d checksum=%lld\n",
           id, cat, param, iters, bound, ok, checksum);
    g_term_records++;
    if (!ok) {
        fprintf(stderr, "ORACLE ERROR: variant/bound failure on %s param=%lld\n", id, param);
        exit(3);
    }
}

static void emit_nonterm(const char *id, const char *cat, int steps, int exceeded) {
    printf("NONTERM id=%s cat=%s steps=%d exceeded=%d\n", id, cat, steps, exceeded);
    g_nonterm_controls++;
    if (!exceeded || steps != MAX_STEPS) {
        fprintf(stderr, "ORACLE ERROR: nonterm control %s exited early at steps=%d\n", id, steps);
        exit(4);
    }
}

/* ========================================================================= */
/* Part 1: Concrete Terminating Loops                                        */
/* ========================================================================= */

static int nonrec_helper_step(int x) {
    return (x * 3 + 1) & 0x7FFF;
}

static void run_terminating_affine(void) {
    /* 1. Simple ascending for: i < 100, step +1 */
    {
        long long iters = 0, bound = 100, sum = 0;
        int vok = 1;
        for (int i = 0; i < 100; i++) {
            vok &= check_variant_step(bound, iters);
            sum += i;
            iters++;
        }
        emit_term("t_aff_01_simple_for", "affine_loop", 100, iters, bound, vok, sum);
    }

    /* 2. Inclusive upper bound: i <= 50, step +1 */
    {
        long long iters = 0, bound = 51, sum = 0;
        int vok = 1;
        for (int i = 0; i <= 50; i++) {
            vok &= check_variant_step(bound, iters);
            sum += i;
            iters++;
        }
        emit_term("t_aff_02_le_bound", "affine_loop", 50, iters, bound, vok, sum);
    }

    /* 3. Countdown strict lower bound: i > 0, step -1 */
    {
        long long iters = 0, bound = 100, sum = 0;
        int vok = 1;
        for (int i = 100; i > 0; i--) {
            vok &= check_variant_step(bound, iters);
            sum += i;
            iters++;
        }
        emit_term("t_aff_03_countdown_gt", "affine_loop", 100, iters, bound, vok, sum);
    }

    /* 4. Countdown inclusive lower bound: i >= 0, step -1 */
    {
        long long iters = 0, bound = 51, sum = 0;
        int vok = 1;
        for (int i = 50; i >= 0; i--) {
            vok &= check_variant_step(bound, iters);
            sum += i;
            iters++;
        }
        emit_term("t_aff_04_countdown_ge", "affine_loop", 50, iters, bound, vok, sum);
    }

    /* 5. Non-unit positive stride: i < 97, step +3 */
    {
        long long iters = 0, bound = 33, sum = 0;
        int vok = 1;
        for (int i = 0; i < 97; i += 3) {
            vok &= check_variant_step(bound, iters);
            sum += i;
            iters++;
        }
        emit_term("t_aff_05_stride_3", "affine_loop", 97, iters, bound, vok, sum);
    }

    /* 6. Non-unit negative stride: i > 5, step -4 */
    {
        long long iters = 0, bound = 24, sum = 0;
        int vok = 1;
        for (int i = 100; i > 5; i -= 4) {
            vok &= check_variant_step(bound, iters);
            sum += i;
            iters++;
        }
        emit_term("t_aff_06_stride_neg_4", "affine_loop", 100, iters, bound, vok, sum);
    }

    /* 7. Symbolic upper limit n in [0, 1000] swept across concrete values */
    {
        static const int ns[] = {0, 1, 2, 5, 17, 50, 100, 250, 500, 1000};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int n = ns[idx];
            long long iters = 0, bound = 1000, sum = 0;
            int vok = 1;
            for (int i = 0; i < n; i++) {
                vok &= check_variant_step(bound, iters);
                sum += i;
                iters++;
            }
            emit_term("t_aff_07_symbolic_n", "affine_loop", n, iters, bound, vok, sum);
        }
    }

    /* 8. Symbolic initial value and bound in [-500, 500] */
    {
        static const int pairs[][2] = {
            {-500, 500}, {-100, 100}, {0, 0}, {50, 10}, {10, 25}, {-50, -10}, {499, 500}
        };
        for (size_t idx = 0; idx < sizeof(pairs) / sizeof(pairs[0]); idx++) {
            int i0 = pairs[idx][0];
            int n = pairs[idx][1];
            long long iters = 0, bound = 1000, sum = 0;
            int vok = 1;
            for (int i = i0; i < n; i++) {
                vok &= check_variant_step(bound, iters);
                sum += i;
                iters++;
            }
            emit_term("t_aff_08_symbolic_init_bound", "affine_loop",
                      (long long)i0 * 10000 + n, iters, bound, vok, sum);
        }
    }

    /* 9. Symbolic countdown while loop with step -2, n in [0, 500] */
    {
        static const int ns[] = {0, 1, 2, 7, 100, 500};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int i = ns[idx];
            long long iters = 0, bound = 250, sum = 0;
            int vok = 1;
            while (i > 0) {
                vok &= check_variant_step(bound, iters);
                sum += i;
                i -= 2;
                iters++;
            }
            emit_term("t_aff_09_symbolic_countdown", "affine_loop", ns[idx], iters, bound, vok, sum);
        }
    }

    /* 10. do-while affine loop with symbolic bound n in [0, 100] and stride +5 */
    {
        static const int ns[] = {0, 1, 5, 23, 100};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int n = ns[idx];
            int i = 0;
            long long iters = 0, bound = 21, sum = 0;
            int vok = 1;
            do {
                vok &= check_variant_step(bound, iters);
                sum += i;
                i += 5;
                iters++;
            } while (i < n);
            emit_term("t_aff_10_do_while_affine", "affine_loop", n, iters, bound, vok, sum);
        }
    }

    /* 11. Divisible != ascending: i != 20, step +2 */
    {
        long long iters = 0, bound = 10, sum = 0;
        int vok = 1;
        for (int i = 0; i != 20; i += 2) {
            vok &= check_variant_step(bound, iters);
            sum += i;
            iters++;
        }
        emit_term("t_aff_11_neq_divisible_pos", "affine_loop", 20, iters, bound, vok, sum);
    }

    /* 12. Divisible != countdown: i != 0, step -3 */
    {
        long long iters = 0, bound = 10, sum = 0;
        int vok = 1;
        for (int i = 30; i != 0; i -= 3) {
            vok &= check_variant_step(bound, iters);
            sum += i;
            iters++;
        }
        emit_term("t_aff_12_neq_divisible_neg", "affine_loop", 30, iters, bound, vok, sum);
    }

    /* 13. Divisible != symbolic even target 2*k, k in [0, 100] */
    {
        static const int ks[] = {0, 1, 5, 25, 100};
        for (size_t idx = 0; idx < sizeof(ks) / sizeof(ks[0]); idx++) {
            int n = 2 * ks[idx];
            long long iters = 0, bound = 100, sum = 0;
            int vok = 1;
            for (int i = 0; i != n; i += 2) {
                vok &= check_variant_step(bound, iters);
                sum += i;
                iters++;
            }
            emit_term("t_aff_13_neq_symbolic_even", "affine_loop", ks[idx], iters, bound, vok, sum);
        }
    }

    /* 14. Two converging counters: i < j, i++, j-- */
    {
        static const int ns[] = {0, 1, 10, 51, 200};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int i = 0, j = ns[idx];
            long long iters = 0, bound = 100, sum = 0;
            int vok = 1;
            while (i < j) {
                vok &= check_variant_step(bound, iters);
                sum += (j - i);
                i++;
                j--;
                iters++;
            }
            emit_term("t_aff_14_two_var_converge", "affine_loop", ns[idx], iters, bound, vok, sum);
        }
    }

    /* 15. Multi-variable sum guard: i + j < n */
    {
        static const int ns[] = {0, 1, 20, 99, 200};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int n = ns[idx], i = 0, j = 0;
            long long iters = 0, bound = 67, sum = 0;
            int vok = 1;
            while (i + j < n) {
                vok &= check_variant_step(bound, iters);
                sum += (i + j);
                i += 1;
                j += 2;
                iters++;
            }
            emit_term("t_aff_15_sum_guard", "affine_loop", n, iters, bound, vok, sum);
        }
    }

    /* 16. Multi-variable diff guard: a - b > 0 */
    {
        static const int ds[] = {0, 1, 15, 80};
        for (size_t idx = 0; idx < sizeof(ds) / sizeof(ds[0]); idx++) {
            int a = ds[idx], b = 0;
            long long iters = 0, bound = 27, sum = 0;
            int vok = 1;
            while (a - b > 0) {
                vok &= check_variant_step(bound, iters);
                sum += (a - b);
                a -= 2;
                b += 1;
                iters++;
            }
            emit_term("t_aff_16_diff_guard", "affine_loop", ds[idx], iters, bound, vok, sum);
        }
    }

    /* 17. Sequential loops reusing counter variable i */
    {
        long long it1 = 0, it2 = 0, it3 = 0, sum = 0;
        int vok = 1;
        int i;
        for (i = 0; i < 10; i++) { vok &= check_variant_step(10, it1); sum += i; it1++; }
        for (i = 0; i < 20; i++) { vok &= check_variant_step(20, it2); sum += i; it2++; }
        for (i = 15; i > 0; i--) { vok &= check_variant_step(15, it3); sum += i; it3++; }
        emit_term("t_aff_20_sequential_loops", "affine_loop", 3, it1 + it2 + it3, 45, vok, sum);
    }

    /* 18. Conditional step (+1 or +2) both advancing toward n */
    {
        static const int ns[] = {0, 1, 15, 100};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int n = ns[idx], i = 0;
            long long iters = 0, bound = 100, sum = 0;
            int vok = 1;
            while (i < n) {
                vok &= check_variant_step(bound, iters);
                sum += i;
                if ((i & 1) == 0) {
                    i += 1;
                } else {
                    i += 2;
                }
                iters++;
            }
            emit_term("t_aff_21_conditional_step", "affine_loop", n, iters, bound, vok, sum);
        }
    }

    /* 19. Early break on match in 64-element array */
    {
        static const int targets[] = {0, 5, 31, 63, -1};
        for (size_t idx = 0; idx < sizeof(targets) / sizeof(targets[0]); idx++) {
            int target = targets[idx];
            long long iters = 0, bound = 64, found = -1;
            int vok = 1;
            for (int i = 0; i < 64; i++) {
                vok &= check_variant_step(bound, iters);
                iters++;
                if (i == target) {
                    found = i;
                    break;
                }
            }
            emit_term("t_aff_22_early_break", "affine_loop", target, iters, bound, vok, found);
        }
    }

    /* 20. Continue branch on modulo condition */
    {
        static const int ns[] = {0, 10, 50, 100};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int n = ns[idx];
            long long iters = 0, bound = 100, sum = 0;
            int vok = 1;
            for (int i = 0; i < n; i++) {
                vok &= check_variant_step(bound, iters);
                iters++;
                if ((i % 3) == 0) {
                    continue;
                }
                sum += i;
            }
            emit_term("t_aff_23_continue_branch", "affine_loop", n, iters, bound, vok, sum);
        }
    }

    /* 21. Negative signed range */
    {
        long long iters = 0, bound = 30, sum = 0;
        int vok = 1;
        for (int i = -100; i < -10; i += 3) {
            vok &= check_variant_step(bound, iters);
            sum += i;
            iters++;
        }
        emit_term("t_aff_24_negative_range", "affine_loop", -100, iters, bound, vok, sum);
    }

    /* 22. Loop invoking non-recursive helper */
    {
        long long iters = 0, bound = 40;
        int acc = 1;
        int vok = 1;
        for (int i = 0; i < 40; i++) {
            vok &= check_variant_step(bound, iters);
            acc = nonrec_helper_step(acc + i);
            iters++;
        }
        emit_term("t_aff_25_helper_call", "affine_loop", 40, iters, bound, vok, acc);
    }
}

static void run_terminating_unsigned(void) {
    /* Safe uint32_t ascending loop */
    {
        long long iters = 0, bound = 1000, sum = 0;
        int vok = 1;
        for (uint32_t u = 0u; u < 1000u; u++) {
            vok &= check_variant_step(bound, iters);
            sum += (long long)u;
            iters++;
        }
        emit_term("t_bv_01_uint32_up", "bitvector_unsigned", 1000, iters, bound, vok, sum);
    }

    /* Safe symbolic uint32_t bound in [0, 500] */
    {
        static const uint32_t ns[] = {0u, 1u, 17u, 250u, 500u};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            uint32_t n = ns[idx];
            long long iters = 0, bound = 500, sum = 0;
            int vok = 1;
            for (uint32_t u = 0u; u < n; u++) {
                vok &= check_variant_step(bound, iters);
                sum += (long long)u;
                iters++;
            }
            emit_term("t_bv_02_uint32_sym_bound", "bitvector_unsigned", (long long)n, iters, bound, vok, sum);
        }
    }

    /* Safe uint32_t countdown with strict u > 0u */
    {
        static const uint32_t ns[] = {0u, 1u, 42u, 300u};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            uint32_t u = ns[idx];
            long long iters = 0, bound = 300, sum = 0;
            int vok = 1;
            while (u > 0u) {
                vok &= check_variant_step(bound, iters);
                sum += (long long)u;
                u--;
                iters++;
            }
            emit_term("t_bv_03_uint32_down_gt", "bitvector_unsigned", (long long)ns[idx], iters, bound, vok, sum);
        }
    }

    /* Safe uint32_t stride +4 far below UINT32_MAX */
    {
        long long iters = 0, bound = 100, sum = 0;
        int vok = 1;
        for (uint32_t u = 0u; u < 400u; u += 4u) {
            vok &= check_variant_step(bound, iters);
            sum += (long long)u;
            iters++;
        }
        emit_term("t_bv_04_uint32_stride_safe", "bitvector_unsigned", 400, iters, bound, vok, sum);
    }

    /* Safe uint8_t stride +2 bounded at 200 (no 8-bit wrap) */
    {
        long long iters = 0, bound = 101, sum = 0;
        int vok = 1;
        for (uint8_t u = 0u; u <= 200u; u = (uint8_t)(u + 2u)) {
            vok &= check_variant_step(bound, iters);
            sum += (long long)u;
            iters++;
        }
        emit_term("t_bv_05_uint8_safe_le", "bitvector_unsigned", 200, iters, bound, vok, sum);
    }

    /* Safe uint64_t ascending stride +8 */
    {
        long long iters = 0, bound = 100, sum = 0;
        int vok = 1;
        for (uint64_t u = 0ULL; u < 800ULL; u += 8ULL) {
            vok &= check_variant_step(bound, iters);
            sum += (long long)u;
            iters++;
        }
        emit_term("t_bv_06_uint64_up", "bitvector_unsigned", 800, iters, bound, vok, sum);
    }

    /* Safe unsigned divisible != 64u with stride +4u */
    {
        long long iters = 0, bound = 16, sum = 0;
        int vok = 1;
        for (uint32_t u = 0u; u != 64u; u += 4u) {
            vok &= check_variant_step(bound, iters);
            sum += (long long)u;
            iters++;
        }
        emit_term("t_bv_10_uint_neq_div", "bitvector_unsigned", 64, iters, bound, vok, sum);
    }
}

typedef struct {
    int x;
    int y;
} pair_t;

static void run_terminating_pointers(void) {
    int arr[128];
    for (int i = 0; i < 128; i++) {
        arr[i] = i * 2 + 1;
    }

    /* 1. Fixed-size int array pointer walk p < a + 64 */
    {
        long long iters = 0, bound = 64, sum = 0;
        int vok = 1;
        for (const int *p = arr; p < arr + 64; p++) {
            vok &= check_variant_step(bound, iters);
            sum += *p;
            iters++;
        }
        emit_term("t_ptr_01_array_end", "pointer_loop", 64, iters, bound, vok, sum);
    }

    /* 2. Symbolic pointer walk p < a + n, n in [0, 128] */
    {
        static const int ns[] = {0, 1, 16, 64, 128};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int n = ns[idx];
            long long iters = 0, bound = 128, sum = 0;
            int vok = 1;
            for (const int *p = arr; p < arr + n; p++) {
                vok &= check_variant_step(bound, iters);
                sum += *p;
                iters++;
            }
            emit_term("t_ptr_02_array_sym_len", "pointer_loop", n, iters, bound, vok, sum);
        }
    }

    /* 3. UB-free reverse pointer walk p > a with pre-decrement */
    {
        long long iters = 0, bound = 64, sum = 0;
        int vok = 1;
        const int *p = arr + 64;
        while (p > arr) {
            vok &= check_variant_step(bound, iters);
            --p;
            sum += *p;
            iters++;
        }
        emit_term("t_ptr_03_reverse_ptr", "pointer_loop", 64, iters, bound, vok, sum);
    }

    /* 4. Stride-2 pointer traversal over 64-element array */
    {
        long long iters = 0, bound = 32, sum = 0;
        int vok = 1;
        for (const int *p = arr; p < arr + 64; p += 2) {
            vok &= check_variant_step(bound, iters);
            sum += *p;
            iters++;
        }
        emit_term("t_ptr_04_stride2_ptr", "pointer_loop", 64, iters, bound, vok, sum);
    }

    /* 5. Two-pointer byte buffer copy */
    {
        unsigned char src[64], dst[64];
        for (int i = 0; i < 64; i++) {
            src[i] = (unsigned char)(i + 7);
            dst[i] = 0;
        }
        static const int ns[] = {0, 1, 32, 64};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int n = ns[idx];
            long long iters = 0, bound = 64, sum = 0;
            int vok = 1;
            const unsigned char *s = src;
            unsigned char *d = dst;
            while (s < src + n) {
                vok &= check_variant_step(bound, iters);
                *d = *s;
                sum += *d;
                s++;
                d++;
                iters++;
            }
            emit_term("t_ptr_05_char_buf_copy", "pointer_loop", n, iters, bound, vok, sum);
        }
    }

    /* 6. Struct array pointer walk */
    {
        pair_t ps[32];
        for (int i = 0; i < 32; i++) {
            ps[i].x = i;
            ps[i].y = i * 3;
        }
        long long iters = 0, bound = 32, sum = 0;
        int vok = 1;
        for (const pair_t *p = ps; p < ps + 32; p++) {
            vok &= check_variant_step(bound, iters);
            sum += p->x + p->y;
            iters++;
        }
        emit_term("t_ptr_06_struct_array", "pointer_loop", 32, iters, bound, vok, sum);
    }

    /* 7. Two converging pointers reversing 32-element array in place */
    {
        int buf[32];
        for (int i = 0; i < 32; i++) {
            buf[i] = i + 1;
        }
        long long iters = 0, bound = 16, sum = 0;
        int vok = 1;
        int *lo = buf;
        int *hi = buf + 31;
        while (lo < hi) {
            vok &= check_variant_step(bound, iters);
            int tmp = *lo;
            *lo = *hi;
            *hi = tmp;
            sum += *lo;
            lo++;
            hi--;
            iters++;
        }
        emit_term("t_ptr_08_two_ptr_converge", "pointer_loop", 32, iters, bound, vok, sum);
    }
}

static void run_terminating_backward_goto(void) {
    /* 1. Simple ascending backward-goto loop */
    {
        int i = 0;
        long long iters = 0, bound = 50, sum = 0;
        int vok = 1;
    L_up:
        if (i < 50) {
            vok &= check_variant_step(bound, iters);
            sum += i;
            i++;
            iters++;
            goto L_up;
        }
        emit_term("t_goto_01_simple_up", "backward_goto", 50, iters, bound, vok, sum);
    }

    /* 2. Symbolic countdown backward-goto loop */
    {
        static const int ns[] = {0, 1, 25, 100};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int i = ns[idx];
            long long iters = 0, bound = 100, sum = 0;
            int vok = 1;
        L_down:
            if (i > 0) {
                vok &= check_variant_step(bound, iters);
                sum += i;
                i--;
                iters++;
                goto L_down;
            }
            emit_term("t_goto_02_countdown", "backward_goto", ns[idx], iters, bound, vok, sum);
        }
    }

    /* 3. Bottom-tested backward-goto loop with stride +3 */
    {
        static const int ns[] = {0, 1, 30, 97};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int n = ns[idx];
            int i = 0;
            long long iters = 0, bound = 33, sum = 0;
            int vok = 1;
        L_stride:
            vok &= check_variant_step(bound, iters);
            sum += i;
            i += 3;
            iters++;
            if (i < n) {
                goto L_stride;
            }
            emit_term("t_goto_03_stride_sym", "backward_goto", n, iters, bound, vok, sum);
        }
    }

    /* 4. Backward-goto loop with early forward-goto exit */
    {
        static const int ns[] = {0, 10, 50};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int n = ns[idx];
            int i = 0;
            long long iters = 0, bound = 50, sum = 0;
            int vok = 1;
        L_twoexit:
            if (i >= n) {
                goto L_done;
            }
            vok &= check_variant_step(bound, iters);
            sum += i;
            iters++;
            if (i == 21) {
                goto L_done;
            }
            i++;
            goto L_twoexit;
        L_done:
            emit_term("t_goto_04_two_exit_goto", "backward_goto", n, iters, bound, vok, sum);
        }
    }

    /* 5. Backward-goto loop with divisible != exit */
    {
        int i = 0;
        long long iters = 0, bound = 6, sum = 0;
        int vok = 1;
    L_neq:
        if (i != 24) {
            vok &= check_variant_step(bound, iters);
            sum += i;
            i += 4;
            iters++;
            goto L_neq;
        }
        emit_term("t_goto_06_neq_goto", "backward_goto", 24, iters, bound, vok, sum);
    }

    /* 6. Irreducible two-entry bounded cycle */
    {
        static const int ns[] = {0, 1, 10, 40};
        for (size_t idx = 0; idx < sizeof(ns) / sizeof(ns[0]); idx++) {
            int k = ns[idx];
            long long iters = 0, bound = 40, sum = 0;
            int vok = 1;
            if ((k & 1) == 0) {
                goto L_entry_a;
            } else {
                goto L_entry_b;
            }
        L_entry_a:
            if (k <= 0) {
                goto L_irred_done;
            }
            vok &= check_variant_step(bound, iters);
            sum += k;
            k--;
            iters++;
            if (k <= 0) {
                goto L_irred_done;
            }
        L_entry_b:
            if (k <= 0) {
                goto L_irred_done;
            }
            vok &= check_variant_step(bound, iters);
            sum += k * 2;
            k--;
            iters++;
            goto L_entry_a;
        L_irred_done:
            emit_term("t_goto_07_irreducible_bounded", "backward_goto", ns[idx], iters, bound, vok, sum);
        }
    }
}

/* ========================================================================= */
/* Part 2: Nested Loop Counter Traces (for wto_step_rank Verification)       */
/* ========================================================================= */

static void run_nested_traces(void) {
    /* 1. Rectangular 2D nested loop: outer 0..5 (bound 6), inner 0..4 (bound 5) */
    {
        int steps = 0;
        printf("NESTED id=t_aff_17_nested_rect bounds=6,5 steps=%d trace=", 6 * 6);
        int first = 1;
        for (int i = 0; i <= 5; i++) {
            for (int j = 0; j <= 5; j++) {
                if (!first) {
                    putchar(',');
                }
                first = 0;
                printf("%d:%d", i, j);
                steps++;
            }
        }
        putchar('\n');
        g_nested_records++;
        if (steps != 36) {
            exit(3);
        }
    }

    /* 2. Triangular 2D nested loop: outer i=0..5 (bound 6), inner j=0..(5-i) (bound 6) */
    {
        int steps = 0;
        printf("NESTED id=t_aff_18_nested_triangular bounds=6,6 steps=21 trace=");
        int first = 1;
        for (int i = 0; i <= 5; i++) {
            for (int j = 0; j <= 5 - i; j++) {
                if (!first) {
                    putchar(',');
                }
                first = 0;
                printf("%d:%d", i, j);
                steps++;
            }
        }
        putchar('\n');
        g_nested_records++;
        if (steps != 21) {
            exit(3);
        }
    }

    /* 3. 3D nested loop: bounds 3,3,3 */
    {
        int steps = 0;
        printf("NESTED id=t_aff_19_nested_3d bounds=3,3,3 steps=27 trace=");
        int first = 1;
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                for (int k = 0; k < 3; k++) {
                    if (!first) {
                        putchar(',');
                    }
                    first = 0;
                    printf("%d:%d:%d", i, j, k);
                    steps++;
                }
            }
        }
        putchar('\n');
        g_nested_records++;
        if (steps != 27) {
            exit(3);
        }
    }

    /* 4. Nested backward-goto loops: bounds 5,4 */
    {
        int i = 0, steps = 0, first = 1;
        printf("NESTED id=t_goto_05_nested_goto bounds=5,4 steps=20 trace=");
    L_outer:
        if (i < 5) {
            int j = 0;
        L_inner:
            if (j < 4) {
                if (!first) {
                    putchar(',');
                }
                first = 0;
                printf("%d:%d", i, j);
                steps++;
                j++;
                goto L_inner;
            }
            i++;
            goto L_outer;
        }
        putchar('\n');
        g_nested_records++;
        if (steps != 20) {
            exit(3);
        }
    }
}

/* ========================================================================= */
/* Part 3: 30 Adversarial Non-Terminating Controls (Capped at MAX_STEPS)     */
/* ========================================================================= */

/* Bounded recursion helpers (cap at MAX_STEPS to stay stack-safe and clean). */
static int nt_rec_01_fn(uint32_t n, int *steps) {
    if (*steps >= MAX_STEPS) {
        return 1;
    }
    (*steps)++;
    return nt_rec_01_fn(n + 1u, steps);
}

static int nt_rec_02_fn(int n, int *steps) {
    if (n == 0) {
        return 0;
    }
    if (*steps >= MAX_STEPS) {
        return 1;
    }
    (*steps)++;
    return nt_rec_02_fn(n, steps);
}

static int nt_rec_03_b(uint32_t n, int *steps);
static int nt_rec_03_a(uint32_t n, int *steps) {
    if (*steps >= MAX_STEPS) {
        return 1;
    }
    (*steps)++;
    return nt_rec_03_b(n + 1u, steps);
}
static int nt_rec_03_b(uint32_t n, int *steps) {
    if (*steps >= MAX_STEPS) {
        return 1;
    }
    (*steps)++;
    return nt_rec_03_a(n + 1u, steps);
}

static int nt_rec_04_fn(uint32_t n, int *steps) {
    if (n == 0u) {
        return 0;
    }
    if (*steps >= MAX_STEPS) {
        return 1;
    }
    (*steps)++;
    return nt_rec_04_fn(n + 2u, steps);
}

static int nt_rec_05_helper(uint32_t n, int *steps) {
    if (*steps >= MAX_STEPS) {
        return 1;
    }
    (*steps)++;
    return nt_rec_05_helper(n + 1u, steps);
}

static int nt_rec_06_f2(uint32_t n, int *steps);
static int nt_rec_06_f3(uint32_t n, int *steps);
static int nt_rec_06_f1(uint32_t n, int *steps) {
    if (*steps >= MAX_STEPS) {
        return 1;
    }
    (*steps)++;
    return nt_rec_06_f2(n + 1u, steps);
}
static int nt_rec_06_f2(uint32_t n, int *steps) {
    if (*steps >= MAX_STEPS) {
        return 1;
    }
    (*steps)++;
    return nt_rec_06_f3(n + 1u, steps);
}
static int nt_rec_06_f3(uint32_t n, int *steps) {
    if (*steps >= MAX_STEPS) {
        return 1;
    }
    (*steps)++;
    return nt_rec_06_f1(n + 1u, steps);
}

static void run_nonterm_controls(void) {
    /* --- Category 1: nonterm_unsigned_wrap (8 controls) --- */

    /* 01. for (uint32_t u = 10; u >= 0; u--) -- always true */
    {
        uint32_t u = 10u;
        int steps = 0, exceeded = 0;
        for (;;) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            u--;
        }
        (void)u;
        emit_nonterm("nt_wrap_01_uint32_ge_zero", "nonterm_unsigned_wrap", steps, exceeded);
    }

    /* 02. u < UINT32_MAX with u += 2u starting at UINT32_MAX - 10 (even) */
    {
        uint32_t u = UINT32_MAX - 11u; /* even: skips UINT32_MAX (odd) and wraps to 0 */
        int steps = 0, exceeded = 0;
        while (u < UINT32_MAX) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            u += 2u;
        }
        emit_nonterm("nt_wrap_02_uint32_lt_uintmax_stride2", "nonterm_unsigned_wrap", steps, exceeded);
    }

    /* 03. u = 1u; while (u != 0u) u += 2u */
    {
        uint32_t u = 1u;
        int steps = 0, exceeded = 0;
        while (u != 0u) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            u += 2u;
        }
        emit_nonterm("nt_wrap_03_uint32_odd_neq_zero", "nonterm_unsigned_wrap", steps, exceeded);
    }

    /* 04. u <= UINT32_MAX */
    {
        uint32_t u = UINT32_MAX - 5u;
        int steps = 0, exceeded = 0;
        for (;;) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            u++;
        }
        (void)u;
        emit_nonterm("nt_wrap_04_uint32_le_uintmax", "nonterm_unsigned_wrap", steps, exceeded);
    }

    /* 05. 64-bit unsigned stride-2 wraparound: u < UINT64_MAX, u += 2ULL */
    {
        uint64_t u = UINT64_MAX - 11ULL;
        int steps = 0, exceeded = 0;
        while (u < UINT64_MAX) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            u += 2ULL;
        }
        emit_nonterm("nt_wrap_05_uint64_lt_max_stride2", "nonterm_unsigned_wrap", steps, exceeded);
    }

    /* 06. uint8_t wraparound: u < 255, u = (uint8_t)(u + 2) */
    {
        uint8_t u = 0u;
        int steps = 0, exceeded = 0;
        while (u < 255u) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            u = (uint8_t)(u + 2u);
        }
        emit_nonterm("nt_wrap_06_uint8_wrap_stride2", "nonterm_unsigned_wrap", steps, exceeded);
    }

    /* 07. uint16_t odd wraparound: u = 1; while (u != 0) u = (uint16_t)(u + 2) */
    {
        uint16_t u = 1u;
        int steps = 0, exceeded = 0;
        while (u != 0u) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            u = (uint16_t)(u + 2u);
        }
        emit_nonterm("nt_wrap_07_uint16_odd_neq_zero", "nonterm_unsigned_wrap", steps, exceeded);
    }

    /* 08. Symbolic unsigned bound reaching UINT32_MAX with stride +2u */
    {
        uint32_t n = UINT32_MAX;
        uint32_t u = UINT32_MAX - 11u;
        int steps = 0, exceeded = 0;
        while (u < n) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            u += 2u;
        }
        emit_nonterm("nt_wrap_08_uint32_sym_n_near_max", "nonterm_unsigned_wrap", steps, exceeded);
    }

    /* --- Category 2: nonterm_step_skip (5 controls) --- */

    /* 09. Non-divisible != step-skip: for (int i = 0; i != 11; i += 2) */
    {
        int i = 0, steps = 0, exceeded = 0;
        while (i != 11) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            i += 2;
        }
        emit_nonterm("nt_step_01_int_neq_nondiv", "nonterm_step_skip", steps, exceeded);
    }

    /* 10. Wrong-direction decrement: for (int i = 0; i < 10; i--) */
    {
        int i = 0, steps = 0, exceeded = 0;
        while (i < 10) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            i--;
        }
        emit_nonterm("nt_step_02_int_wrong_dir_dec", "nonterm_step_skip", steps, exceeded);
    }

    /* 11. Wrong-direction increment: for (int i = 10; i > 0; i++) */
    {
        int i = 10, steps = 0, exceeded = 0;
        while (i > 0) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            i++;
        }
        emit_nonterm("nt_step_03_int_wrong_dir_inc", "nonterm_step_skip", steps, exceeded);
    }

    /* 12. Divisible != with wrong sign direction: for (int i = 10; i != 0; i += 2) */
    {
        int i = 10, steps = 0, exceeded = 0;
        while (i != 0) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            i += 2;
        }
        emit_nonterm("nt_step_04_int_neq_wrong_sign", "nonterm_step_skip", steps, exceeded);
    }

    /* 13. UB-free modular step skipping odd target: i = (i + 2) % 10 while i != 7 */
    {
        int i = 0, steps = 0, exceeded = 0;
        while (i != 7) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            i = (i + 2) % 10;
        }
        emit_nonterm("nt_step_05_int_mod_skip", "nonterm_step_skip", steps, exceeded);
    }

    /* --- Category 3: nonterm_backward_goto (6 controls) --- */

    /* 14. Unconditional backward-goto cycle without exit */
    {
        int steps = 0, exceeded = 0;
    L_nt14:
        if (steps >= MAX_STEPS) { exceeded = 1; goto L_nt14_done; }
        steps++;
        goto L_nt14;
    L_nt14_done:
        emit_nonterm("nt_goto_01_uncond_cycle", "nonterm_backward_goto", steps, exceeded);
    }

    /* 15. Backward-goto loop with always-true unsigned >= 0 guard */
    {
        uint32_t u = 5u;
        volatile uint32_t zero_floor = 0u;
        int steps = 0, exceeded = 0;
    L_nt15:
        if (steps >= MAX_STEPS) { exceeded = 1; goto L_nt15_done; }
        steps++;
        u--;
        if (u >= zero_floor) {
            goto L_nt15;
        }
    L_nt15_done:
        emit_nonterm("nt_goto_02_false_exit_guard", "nonterm_backward_goto", steps, exceeded);
    }

    /* 16. Backward-goto loop whose decrement branch is unreachable */
    {
        int i = 5, flag = 0, steps = 0, exceeded = 0;
    L_nt16:
        if (i <= 0) { goto L_nt16_done; }
        if (steps >= MAX_STEPS) { exceeded = 1; goto L_nt16_done; }
        steps++;
        if (flag != 0) {
            i--;
        }
        goto L_nt16;
    L_nt16_done:
        emit_nonterm("nt_goto_03_nonprogress_goto", "nonterm_backward_goto", steps, exceeded);
    }

    /* 17. Irreducible two-entry ping-pong goto cycle with no exit */
    {
        int x = 0, steps = 0, exceeded = 0;
        if (x == 0) { goto L_nt17_a; } else { goto L_nt17_b; }
    L_nt17_a:
        if (steps >= MAX_STEPS) { exceeded = 1; goto L_nt17_done; }
        steps++;
        x = 1;
        goto L_nt17_b;
    L_nt17_b:
        if (steps >= MAX_STEPS) { exceeded = 1; goto L_nt17_done; }
        steps++;
        x = 0;
        goto L_nt17_a;
    L_nt17_done:
        emit_nonterm("nt_goto_04_irreducible_cycle", "nonterm_backward_goto", steps, exceeded);
    }

    /* 18. Outer affine loop sabotaged by backward goto resetting outer counter */
    {
        int i = 0, steps = 0, exceeded = 0;
    L_nt18:
        if (i >= 10) { goto L_nt18_done; }
        if (steps >= MAX_STEPS) { exceeded = 1; goto L_nt18_done; }
        steps++;
        i++;
        if (i == 5) {
            i = 0;
        }
        goto L_nt18;
    L_nt18_done:
        emit_nonterm("nt_goto_05_nested_goto_reset", "nonterm_backward_goto", steps, exceeded);
    }

    /* 19. Backward-goto loop with unsigned non-divisible != 11u and u += 2u */
    {
        uint32_t u = 0u;
        int steps = 0, exceeded = 0;
    L_nt19:
        if (u != 11u) {
            if (steps >= MAX_STEPS) { exceeded = 1; goto L_nt19_done; }
            steps++;
            u += 2u;
            goto L_nt19;
        }
    L_nt19_done:
        emit_nonterm("nt_goto_06_goto_skip_neq", "nonterm_backward_goto", steps, exceeded);
    }

    /* --- Category 4: nonterm_recursion (6 controls) --- */

    /* 20. Direct infinite recursion f(n) -> f(n + 1u) */
    {
        int steps = 0;
        int exceeded = nt_rec_01_fn(0u, &steps);
        emit_nonterm("nt_rec_01_direct_inc", "nonterm_recursion", steps, exceeded);
    }

    /* 21. Direct recursion with unreachable base case for input 5 */
    {
        int steps = 0;
        int exceeded = nt_rec_02_fn(5, &steps);
        emit_nonterm("nt_rec_02_direct_const", "nonterm_recursion", steps, exceeded);
    }

    /* 22. Mutual infinite recursion ping_a <-> ping_b */
    {
        int steps = 0;
        int exceeded = nt_rec_03_a(0u, &steps);
        emit_nonterm("nt_rec_03_mutual_even_odd", "nonterm_recursion", steps, exceeded);
    }

    /* 23. Tail recursion skipping base case (odd start, +2u step, base 0u) */
    {
        int steps = 0;
        int exceeded = nt_rec_04_fn(1u, &steps);
        emit_nonterm("nt_rec_04_tail_no_base", "nonterm_recursion", steps, exceeded);
    }

    /* 24. Bounded affine loop calling an infinitely recursive helper */
    {
        int steps = 0, exceeded = 0;
        for (int i = 0; i < 5; i++) {
            exceeded = nt_rec_05_helper((uint32_t)i, &steps);
            if (exceeded) {
                break;
            }
        }
        emit_nonterm("nt_rec_05_loop_calls_rec", "nonterm_recursion", steps, exceeded);
    }

    /* 25. 3-function mutual recursion cycle f1 -> f2 -> f3 -> f1 */
    {
        int steps = 0;
        int exceeded = nt_rec_06_f1(0u, &steps);
        emit_nonterm("nt_rec_06_mutual_3cycle", "nonterm_recursion", steps, exceeded);
    }

    /* --- Category 5: nonterm_data_ptr (5 controls) --- */

    /* 26. Unconditional while (1) */
    {
        int steps = 0, exceeded = 0;
        while (1) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
        }
        emit_nonterm("nt_misc_01_while_one", "nonterm_data_ptr", steps, exceeded);
    }

    /* 27. Stagnant counter while (x > 0) { x = x + 0; } */
    {
        int x = 7, steps = 0, exceeded = 0;
        volatile int delta = 0;
        while (x > 0) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            x = x + delta;
        }
        emit_nonterm("nt_misc_02_stagnant_var", "nonterm_data_ptr", steps, exceeded);
    }

    /* 28. Pointer loop where p < end never advances p */
    {
        int buf[8] = {0, 1, 2, 3, 4, 5, 6, 7};
        const int *p = buf;
        const int *end = buf + 8;
        int steps = 0, exceeded = 0;
        while (p < end) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
        }
        emit_nonterm("nt_misc_03_nonprogress_ptr", "nonterm_data_ptr", steps, exceeded);
    }

    /* 29. Nested loop where inner loop resets outer counter i = 0 */
    {
        int steps = 0, exceeded = 0;
        for (int i = 0; i < 10; i++) {
            for (int j = 0; j < 2; j++) {
                if (steps >= MAX_STEPS) { exceeded = 1; break; }
                steps++;
                if (j == 1 && i == 3) {
                    i = 0;
                }
            }
            if (exceeded) {
                break;
            }
        }
        emit_nonterm("nt_misc_04_outer_reset_in_inner", "nonterm_data_ptr", steps, exceeded);
    }

    /* 30. Aliased pointer write *pi = 0 resetting loop counter i */
    {
        int i = 0;
        int *pi = &i;
        int steps = 0, exceeded = 0;
        while (i < 10) {
            if (steps >= MAX_STEPS) { exceeded = 1; break; }
            steps++;
            i++;
            if (i == 4) {
                *pi = 0;
            }
        }
        emit_nonterm("nt_misc_05_aliased_ptr_reset", "nonterm_data_ptr", steps, exceeded);
    }
}

int main(void) {
    run_terminating_affine();
    run_terminating_unsigned();
    run_terminating_pointers();
    run_terminating_backward_goto();
    run_nested_traces();
    run_nonterm_controls();

    printf("SUMMARY term_records=%d nested_records=%d nonterm_controls=%d variant_checks=%lld\n",
           g_term_records, g_nested_records, g_nonterm_controls, g_variant_checks);
    return 0;
}
