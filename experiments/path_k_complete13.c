/* Path K: the complete list of restrictive primes for exponent 13, by computation.

   The same check as experiments/path_k_complete11.py, written in C because the bound
   schurBound(13) = 16,926,797,486 is out of reach for Python. Works for any odd prime
   exponent p with schurBound(p) < 2^62; p = 11 reproduces the Python numbers exactly.

   For every prime q = 1 (mod 2p) up to the bound, put n = (q - 1) / p. A nonzero residue r is a
   p-th power exactly when r^n = 1 (mod q), and q is NOT restrictive exactly when two
   consecutive residues h, h + 1 are both p-th powers. The program tries h = 1, 2, 3, ... and
   stops at the first such pair. If there is none among all residues, q is restrictive.
   (q = 2 is restrictive, and no other prime q != 1 (mod p) is: Lean theorems.)

   Two shortcuts, neither changes what is decided:
     * r -> r^n is multiplicative, so a modular power is computed only for prime r;
     * the arithmetic modulo q is done in Montgomery form.

   build:  gcc -O2 -fopenmp -o path_k_complete13 experiments/path_k_complete13.c -lm
   usage:  ./path_k_complete13 [p] [bound]        (defaults: 13, schurBound(p)); 2 threads
*/
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;

#define SEGMENT (1 << 18) /* values of j per segment */
#define MAXH (1 << 22)    /* longest search for a pair; never reached for large q */
#define THREADS 2

static u64 schur_bound(int n) {
    u64 s = 1;
    for (int k = 1; k <= n; k++) s = (u64)k * s + 1;
    return s;
}

static inline u64 mont_mul(u64 a, u64 b, u64 q, u64 nq) {
    u128 t = (u128)a * b;
    u64 m = (u64)t * nq;
    u64 r = (u64)((t + (u128)m * q) >> 64);
    return r >= q ? r - q : r;
}

static u64 inv_mod(u64 a, u64 r) { /* a^-1 mod r, r prime, by a^(r-2) */
    u64 result = 1, base = a % r, e = r - 2;
    while (e) {
        if (e & 1) result = (u128)result * base % r;
        base = (u128)base * base % r;
        e >>= 1;
    }
    return result;
}

int main(int argc, char **argv) {
    int p = argc > 1 ? atoi(argv[1]) : 13;
    u64 bound = argc > 2 ? strtoull(argv[2], 0, 10) : schur_bound(p);
    u64 m = 2 * (u64)p;
    u64 j_max = (bound - 1) / m; /* q = m j + 1 <= bound */
    double t0 = omp_get_wtime();

    /* sieving primes up to sqrt(bound), and for each the residue of j to strike */
    u64 root = (u64)sqrtl((long double)bound) + 2;
    char *comp = calloc(root + 1, 1);
    u64 *sp = malloc((root + 1) * sizeof(u64)), *sj = malloc((root + 1) * sizeof(u64));
    size_t nsp = 0;
    for (u64 i = 2; i <= root; i++) {
        if (comp[i]) continue;
        for (u64 k = i * i; k <= root; k += i) comp[k] = 1;
        if (m % i == 0) continue;
        sp[nsp] = i;
        sj[nsp] = (i - inv_mod(m % i, i)) % i; /* m j + 1 = 0 (mod i) */
        nsp++;
    }

    /* least prime factor of the small numbers r */
    uint32_t *lpf = calloc(MAXH + 1, sizeof(uint32_t));
    for (u64 i = 2; i <= MAXH; i++)
        if (!lpf[i])
            for (u64 k = i; k <= MAXH; k += i)
                if (!lpf[k]) lpf[k] = (uint32_t)i;

    u64 count = 0, total = 0, hard_h = 0, hard_q = 0, undecided = 0;
    u64 restrictive[64];
    int nres = 0;
    long nseg = (long)(j_max / SEGMENT) + 1;

#pragma omp parallel num_threads(THREADS)
    {
        unsigned char *flags = malloc(SEGMENT);
        u64 *chi = malloc((MAXH + 1) * sizeof(u64));
        u64 l_count = 0, l_total = 0, l_hard_h = 0, l_hard_q = 0, l_undecided = 0;
#pragma omp for schedule(dynamic, 4)
        for (long s = 0; s < nseg; s++) {
            u64 j_lo = (u64)s * SEGMENT, j_hi = j_lo + SEGMENT;
            if (j_lo == 0) j_lo = 1;
            if (j_hi > j_max + 1) j_hi = j_max + 1;
            if (j_lo >= j_hi) continue;
            u64 size = j_hi - j_lo;
            memset(flags, 1, size);
            for (size_t i = 0; i < nsp; i++) {
                u64 r = sp[i], j0 = sj[i];
                u64 start = j_lo <= j0 ? j0 : j0 + ((j_lo - j0 + r - 1) / r) * r;
                if (m * start + 1 == r) start += r;
                for (u64 k = start; k < j_hi; k += r) flags[k - j_lo] = 0;
            }
            for (u64 i = 0; i < size; i++) {
                if (!flags[i]) continue;
                u64 q = m * (j_lo + i) + 1, n = (q - 1) / p;
                /* Montgomery constants */
                u64 inv = q;
                for (int k = 0; k < 6; k++) inv *= 2 - q * inv;
                u64 nq = 0 - inv;
                u64 one = (0 - q) % q;               /* 2^64 mod q */
                u64 r2 = (u64)((u128)one * one % q); /* 2^128 mod q */
                u64 limit = q - 1 < MAXH ? q - 1 : MAXH, h = 0;
                int prev = 1; /* 1 is a p-th power */
                chi[1] = one;
                for (u64 r = 2; r <= limit; r++) {
                    u64 c;
                    if (lpf[r] == r) {
                        u64 base = mont_mul(r % q, r2, q, nq), e = n;
                        c = one;
                        while (e) {
                            if (e & 1) c = mont_mul(c, base, q, nq);
                            base = mont_mul(base, base, q, nq);
                            e >>= 1;
                        }
                    } else {
                        c = mont_mul(chi[lpf[r]], chi[r / lpf[r]], q, nq);
                    }
                    chi[r] = c;
                    int cur = (c == one);
                    if (prev && cur) {
                        h = r - 1;
                        break;
                    }
                    prev = cur;
                }
                l_count++;
                if (h) {
                    l_total += h;
                    if (h > l_hard_h || (h == l_hard_h && q > l_hard_q)) {
                        l_hard_h = h;
                        l_hard_q = q;
                    }
                } else if (limit == q - 1) {
#pragma omp critical
                    if (nres < 64) restrictive[nres++] = q;
                } else {
                    l_undecided++;
                }
            }
        }
#pragma omp critical
        {
            count += l_count;
            total += l_total;
            undecided += l_undecided;
            if (l_hard_h > hard_h || (l_hard_h == hard_h && l_hard_q > hard_q)) {
                hard_h = l_hard_h;
                hard_q = l_hard_q;
            }
        }
        free(flags);
        free(chi);
    }

    /* sort the short list of restrictive primes */
    for (int a = 0; a < nres; a++)
        for (int b = a + 1; b < nres; b++)
            if (restrictive[b] < restrictive[a]) {
                u64 t = restrictive[a];
                restrictive[a] = restrictive[b];
                restrictive[b] = t;
            }
    printf("exponent p = %d, all primes q = 1 (mod %llu) with q <= %llu\n", p,
           (unsigned long long)m, (unsigned long long)bound);
    printf("  primes checked: %llu\n", (unsigned long long)count);
    printf("  restrictive (no two consecutive %d-th powers): [", p);
    for (int a = 0; a < nres; a++)
        printf("%s%llu", a ? ", " : "", (unsigned long long)restrictive[a]);
    printf("]\n");
    printf("  not restrictive, with a witness: %llu\n",
           (unsigned long long)(count - nres - undecided));
    printf("  undecided (search stopped at %d): %llu\n", MAXH, (unsigned long long)undecided);
    printf("  hardest: q = %llu, first pair at h = %llu\n", (unsigned long long)hard_q,
           (unsigned long long)hard_h);
    printf("  mean h over the non-restrictive primes: %.1f\n",
           (double)total / (double)(count - nres - undecided));
    printf("  time: %.0f s, %d threads\n", omp_get_wtime() - t0, THREADS);
    return 0;
}
