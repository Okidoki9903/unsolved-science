/* Brute-force Ding-Helleseth conditions for C_(1,e) over GF(3^m), via Zech logarithms.
 *   bf <m> <family> [h ...]      family: dh8 (e = 3^h + 13) | dh9 (e = (3^(m-1)-1)/2 + 3^h + 1)
 * For each h prints: m h e(mod N) Q1(even) notC1 |Ce| q2_extra q3_extra optimal
 * q2_extra = #solutions of (x+1)^e + x^e + 1 = 0 in GF(3^m) other than x = 1,
 * q3_extra = #solutions of (x+1)^e - x^e - 1 = 0 other than x = 0.
 * Optimal iff e even, e not in C_1, |C_e| = m, q2_extra = q3_extra = 0 (Ding-Helleseth Thm 4.1).
 * Field: GF(3)[x]/(f) with f = x^m + a x^k + b primitive (found by search; order checked = N).
 * Elements are base-3 integers (trit j = coefficient of x^j).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int m; static uint32_t N, P3[40];
static int fa, fk, fb;           /* f = x^m + fa x^fk + fb */
static int trit(uint32_t v, int j) { return (v / P3[j]) % 3; }
static uint32_t addtrit(uint32_t v, int j, int a) { int t = trit(v, j); int u = ((t + a) % 3 + 3) % 3; return v - t * P3[j] + u * P3[j]; }
static uint32_t mulx(uint32_t v) {   /* v * x mod f; x^m = -fa x^fk - fb */
    int top = trit(v, m - 1);
    uint32_t w = (v - top * P3[m - 1]) * 3;
    if (top) { w = addtrit(w, fk, -top * fa); w = addtrit(w, 0, -top * fb); }
    return w;
}
static uint32_t *EXP, *LOG, *Z;

static int build(void) {         /* returns 1 if f primitive, fills EXP/LOG */
    uint32_t v = 1;
    for (uint32_t i = 0; i < N; i++) {
        if (i > 0 && v == 1) return 0;
        EXP[i] = v; v = mulx(v);
    }
    if (v != 1) return 0;
    for (uint32_t i = 0; i < N; i++) LOG[EXP[i]] = i;
    return 1;
}
static uint64_t mulmod(uint64_t a, uint64_t b) { return (a * b) % N; }
static uint32_t coset_size(uint64_t e) { uint64_t x = e; for (int s = 1; s <= m; s++) { x = (x * 3) % N; if (x == e) return s; } return 0; }
static int in_C1(uint64_t e) { uint64_t x = 1; for (int s = 0; s < m; s++) { if (x == e) return 1; x = (x * 3) % N; } return 0; }

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: bf m dh8|dh9 [h...]\n"); return 2; }
    m = atoi(argv[1]); const char *fam = argv[2];
    P3[0] = 1; for (int j = 1; j <= m; j++) P3[j] = P3[j - 1] * 3;
    N = P3[m] - 1;
    EXP = malloc(sizeof(uint32_t) * N); LOG = malloc(sizeof(uint32_t) * (N + 1)); Z = malloc(sizeof(uint32_t) * N);
    int ok = 0;
    for (fk = 1; fk < m && !ok; fk++) for (fa = 1; fa <= 2 && !ok; fa++) for (fb = 1; fb <= 2 && !ok; fb++) ok = build();
    if (!ok) { fprintf(stderr, "no primitive trinomial found\n"); return 1; }
    fk--; fa--; fb--; /* loops incremented past the hit */
    { char *seen = calloc(N + 1, 1); for (uint32_t i = 0; i < N; i++) { if (EXP[i] == 0 || seen[EXP[i]]) { fprintf(stderr, "EXP not a permutation\n"); return 1; } seen[EXP[i]] = 1; } free(seen); }
    fprintf(stderr, "m=%d f = x^%d + %d x^%d + %d\n", m, m, fa, fk, fb);
    uint32_t half = N / 2;
    for (uint32_t i = 0; i < N; i++) { uint32_t s = addtrit(EXP[i], 0, 1); Z[i] = s ? LOG[s] : UINT32_MAX; }
    int h0 = 0, h1 = m - 1; int nh = argc - 3;
    for (int idx = 0; idx < (nh ? nh : m); idx++) {
        int h = nh ? atoi(argv[3 + idx]) : idx;
        uint64_t e;
        if (!strcmp(fam, "dh8")) e = ((uint64_t)P3[h] + 13) % N;
        else e = ((uint64_t)(P3[m - 1] - 1) / 2 + P3[h] + 1) % N;
        uint64_t q2 = 0, q3 = 0;
        for (uint32_t i = 0; i < N; i++) {           /* x = alpha^i, x != 0 */
            if (Z[i] == UINT32_MAX) {               /* x = -1: (x+1)^e = 0 */
                uint64_t xe = mulmod(e, i);         /* x^e = alpha^xe; check x^e + 1 = 0 (Q3: 0 - x^e - 1 = 0) */
                if (xe == half) { q3++; q2++; }      /* -x^e-1 = 0 and x^e+1 = 0 both mean x^e = -1 */
                continue;
            }
            uint64_t lhs = mulmod(e, Z[i]);          /* log (x+1)^e */
            uint64_t ei = mulmod(e, i);
            uint32_t r = Z[ei];                       /* log(x^e + 1), or none if x^e = -1 */
            if (r == UINT32_MAX) continue;           /* x^e + 1 = 0 but (x+1)^e != 0 */
            if (lhs == r) q3++;
            if (lhs == (r + half) % N && i != 0) q2++;
        }
        /* x = 0: Q3 holds (1 - 0 - 1); Q2: 1 + 0 + 1 = 2 != 0. Expected solutions excluded above: */
        /* Q2's x = 1 (i = 0) excluded by i != 0; Q3 has no nonzero expected solution. */
        int even = (e % 2 == 0), notc1 = !in_C1(e); uint32_t cs = coset_size(e);
        int opt = even && notc1 && cs == (uint32_t)m && q2 == 0 && q3 == 0;
        printf("%d %d %llu %d %d %u %llu %llu %d\n", m, h, (unsigned long long)e, even, notc1, cs,
               (unsigned long long)q2, (unsigned long long)q3, opt);
        fflush(stdout);
    }
    return 0;
}
