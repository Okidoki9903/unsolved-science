/*
 * pure3_check.c -- exhaustive check that the h-vector of every nonempty set of monomials of
 * degree 10 or 11 in x, y, z is unimodal; the degree-12 counterexample is the positive control.
 *
 * Definitions.  S is a nonempty set of monomials of degree e in x, y, z, and h_d(S) is the
 * number of monomials of degree d dividing at least one element of S (d = 0..e).  The
 * vector (h_0..h_e) is nonunimodal iff h_i > h_j < h_k for some i < j < k.  For 1 <= j < e
 * the "front of (j-1,j,e)" is the set of nondominated pairs (c1,c2) = (h_{j-1}-h_j, h_e-h_j)
 * over all such S.  By two short lemmas (section 0; NOT machine-checked here) a nonunimodal
 * S of some degree <= E exists iff some front (j-1,j,e) with e <= E contains a pair >= (1,1).
 *
 * What is checked (output goes to stdout only and is deterministic; no files are used):
 *  A. Exact fronts for every e = 2..12, j = 1..e-1, by a cell-by-cell DP on the complement
 *     of S; each run must account for exactly 2^C(e+2,2) subsets.
 *  B. The same fronts by a second DP (row by row on S itself) for e <= 11 wherever its
 *     64-bit state key fits (all j for e <= 7; j >= 6 for e = 10; j >= 7 for e = 11), and
 *     for the control case (9,10,12); must equal A.
 *  C. Brute force from the divisibility definition over all S for e = 2..5 (e = 6 with
 *     --e6): fronts equal A, no nonunimodal h-vector, Hibi's h_i <= h_j for i <= j <= e-i.
 *  D. Positive control: the Boij-Zanello set of degree 12 has h-vector
 *     (1,3,6,10,15,21,28,33,36,37,36,36,37); only front (9,10,12) has a pair >= (1,1).
 *  E. Main assertion: no front with e <= 11 contains a pair >= (1,1).
 * The last line is "ALL CHECKS PASSED" and the exit code is 0 iff every assertion held.
 * Build:  cc -O2 -o pure3_check pure3_check.c          Run:  ./pure3_check  [--e6]
 */

/* ------------------------------------------------------------------------------------
 * 0. The reduction to fronts (mathematics used, not verified by this program)
 *
 * Lemma 1 (adjacent descent).  If h_i > h_j < h_k with i < j < k, let m be the first index
 * in i..j at which min(h_i, ..., h_j) is attained.  Then m > i, h_{m-1} > h_m, and
 * h_m <= h_j < h_k.  So the triple (m-1, m, k) also witnesses nonunimodality.
 *
 * Lemma 2 (truncation).  Let S' be the set of monomials of degree k dividing an element of
 * S.  A monomial of degree d <= k divides an element of S iff it divides an element of S',
 * so h_d(S') = h_d(S) for d <= k.  Hence a witness (m-1, m, k) for S is a witness
 * (m-1, m, e') for the set S' of degree e' = k.
 *
 * Together: some S of degree <= E is nonunimodal iff for some e <= E and 1 <= j < e there
 * is a nonempty S of degree e with h_{j-1} - h_j >= 1 and h_e - h_j >= 1, i.e. iff the
 * front of (j-1,j,e) contains a pair >= (1,1).  (Degrees e <= 1 have no triple i < j < k.)
 *
 * Hibi's theorem (used only as a control): h_i <= h_j whenever i <= j <= e - i.  With
 * i = j-1 this gives h_{j-1} <= h_j, i.e. c1 <= 0, whenever 2j <= e+1.
 * ------------------------------------------------------------------------------------ */

#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define EMAX 12                      /* largest degree e handled */
#define GOLD 0x9E3779B97F4A7C15ULL   /* multiplicative hashing constant */

/* ====================================================================================
 * 1. Shared helpers: assertion bookkeeping, 128-bit counter, popcount, fronts
 * ==================================================================================== */

static int n_checks = 0, n_failed = 0;

/* Every assertion of the program goes through here. */
static int check(int ok, const char *fmt, ...) {
    n_checks++;
    if (!ok) {
        va_list ap;
        n_failed++;
        printf("CHECK FAILED: ");
        va_start(ap, fmt);
        vprintf(fmt, ap);
        va_end(ap);
        printf("\n");
        fflush(stdout);
    }
    return ok;
}

/* Internal error (out of memory, table overflow): abort without the final success line. */
static void die(const char *msg) {
    printf("FATAL: %s\nABORTED: CHECKS NOT COMPLETED\n", msg);
    fflush(stdout);
    exit(2);
}

static void *xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1, sz);
    if (!p) die("out of memory");
    return p;
}
static void *xrealloc(void *q, size_t n) {
    void *p = realloc(q, n ? n : 1);
    if (!p) die("out of memory");
    return p;
}

/* Unsigned 128-bit counter (the number of subsets, up to 2^91, does not fit in 64 bits). */
typedef struct { uint64_t lo, hi; } Count;

static inline void count_add(Count *x, const Count *y) {
    uint64_t lo = x->lo + y->lo;
    x->hi += y->hi + (lo < x->lo);
    x->lo = lo;
}
static int count_is_pow2(const Count *x, int n) {   /* x == 2^n, 0 <= n < 128 */
    if (n < 64) return x->hi == 0 && x->lo == (1ULL << n);
    return x->lo == 0 && x->hi == (1ULL << (n - 64));
}

static inline int popcount32(uint32_t x) {
    x = x - ((x >> 1) & 0x55555555u);
    x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
    x = (x + (x >> 4)) & 0x0F0F0F0Fu;
    return (int)((x * 0x01010101u) >> 24);
}
static inline int popcount64(uint64_t x) {
    return popcount32((uint32_t)x) + popcount32((uint32_t)(x >> 32));
}

/* A front: nondominated pairs (c1,c2), stored with c1 increasing (so c2 decreasing). */
#define MAXPTS 256
typedef struct { int n; int c1[MAXPTS], c2[MAXPTS]; } Front;

/* Each method collects its points with c1 decreasing; store them in increasing order. */
static void front_set_reversed(Front *f, const int *pc1, const int *pc2, int np) {
    if (np > MAXPTS) die("front too long");
    f->n = np;
    for (int i = 0; i < np; i++) { f->c1[i] = pc1[np - 1 - i]; f->c2[i] = pc2[np - 1 - i]; }
}
static int front_equal(const Front *f, const Front *g) {
    if (f->n != g->n) return 0;
    for (int i = 0; i < f->n; i++)
        if (f->c1[i] != g->c1[i] || f->c2[i] != g->c2[i]) return 0;
    return 1;
}
/* Does the front contain a pair >= (c1,c2) componentwise? */
static int front_dominates(const Front *f, int c1, int c2) {
    for (int i = 0; i < f->n; i++)
        if (f->c1[i] >= c1 && f->c2[i] >= c2) return 1;
    return 0;
}
static int front_max_c1(const Front *f) {
    int m = -100000;
    for (int i = 0; i < f->n; i++)
        if (f->c1[i] > m) m = f->c1[i];
    return m;
}
static void front_print(const Front *f) {
    for (int i = 0; i < f->n; i++) printf(" (%d,%d)", f->c1[i], f->c2[i]);
}

/* ====================================================================================
 * 2. Method A: complement side, cell-by-cell profile DP
 *
 * Points of the triangle Delta_e are q = (a,b) with a, b >= 0, a+b <= e (the monomial
 * x^a y^b z^(e-a-b)).  T = Delta_e \ S is the set of cells that are NOT generators.  For a
 * cell q let f(q) = largest t such that q + Delta_t lies inside T (-1 if q is not in T):
 *     f(a,b) = 1 + min(f(a+1,b), f(a,b+1))  if q in T,   with f = -1 outside the triangle.
 * A monomial of degree j = e-s divides no element of S iff f >= s at the corresponding
 * cell, which gives
 *     h_{j-1} - h_j = #{q : f(q) = s} - (j+1),
 *     h_e - h_j     = C(e+2,2) - C(j+2,2) - #{q in T : f(q) < s}.
 * Cells are processed for a = e..0, b = e-a..0.  State after a cell: the "broken row" of
 * f-values still needed (capped at s+1, stored as f+1 in 4 bits per b), plus one bit "every
 * cell so far is in T" (used to exclude S = empty).  Per state: for each n1 = #{f = s} the
 * minimum n2 = #{q in T : f < s}, and the number of in/out fillings reaching the state.
 * ==================================================================================== */

#define A_INF 200                /* "n1 not reachable" marker in the n1 -> min n2 tables */
#define A_FLAG (1ULL << 63)      /* key bit: every cell so far is in T (S empty so far) */

static int aE, aJ, aS, aW, aN, aK;   /* e, j, s = e-j, table width, C(e+2,2), C(e+2,2)-C(j+2,2) */

typedef struct {
    uint64_t *keys;    /* state keys */
    uint8_t *fr;       /* aW bytes per state: fr[n1] = min n2, or A_INF */
    Count *cnt;        /* number of fillings reaching the state */
    size_t n, cap;     /* states in use, states allocated */
    size_t fr_bytes;   /* bytes allocated for fr */
    uint32_t *ht;      /* open addressing hash table: state index + 1, 0 = empty slot */
    int hbits;
} ALayer;

/* The two layers (current cell, next cell).  Their storage is kept from one (e,j) run to
 * the next and only grows, instead of being allocated and freed once per run (freed blocks
 * are not always returned to the system at once); method_a_release() frees it. */
static ALayer a_layers[2];

/* Make room for `cap` states at the current table width aW. */
static void a_layer_reserve(ALayer *L, size_t cap) {
    if (cap > L->cap) {
        L->cap = cap;
        L->keys = xrealloc(L->keys, cap * sizeof(uint64_t));
        L->cnt = xrealloc(L->cnt, cap * sizeof(Count));
    }
    if (L->cap * (size_t)aW > L->fr_bytes) {
        L->fr_bytes = L->cap * (size_t)aW;
        L->fr = xrealloc(L->fr, L->fr_bytes);
    }
}
static void a_layer_clear(ALayer *L) {
    L->n = 0;
    memset(L->ht, 0, ((size_t)1 << L->hbits) * sizeof(uint32_t));
}
/* Empty the layer at the start of a run (aW may have changed since the last run). */
static void a_layer_begin(ALayer *L) {
    if (!L->ht) {
        L->hbits = 14;
        L->ht = xcalloc((size_t)1 << L->hbits, sizeof(uint32_t));
    }
    if (L->cap * (size_t)aW > L->fr_bytes) {   /* old tables are dead: no need to copy them */
        free(L->fr);
        L->fr = NULL; L->fr_bytes = 0;
    }
    a_layer_reserve(L, L->cap ? L->cap : (size_t)1 << 12);
    a_layer_clear(L);
}
static void method_a_release(void) {
    static const ALayer empty = {0};
    for (int i = 0; i < 2; i++) {
        ALayer *L = &a_layers[i];
        free(L->keys); free(L->fr); free(L->cnt); free(L->ht);
        *L = empty;
    }
}

/* Find the state with this key, or create it (empty table, count 0). */
static size_t a_upsert(ALayer *L, uint64_t key) {
    size_t mask = ((size_t)1 << L->hbits) - 1;
    size_t h = (size_t)((key * GOLD) >> (64 - L->hbits));
    for (;;) {
        uint32_t v = L->ht[h];
        if (!v) break;
        if (L->keys[v - 1] == key) return v - 1;
        h = (h + 1) & mask;
    }
    if (L->n == L->cap) a_layer_reserve(L, L->cap * 2);
    size_t idx = L->n++;
    L->keys[idx] = key;
    memset(L->fr + idx * (size_t)aW, A_INF, (size_t)aW);
    L->cnt[idx].lo = 0; L->cnt[idx].hi = 0;
    L->ht[h] = (uint32_t)(idx + 1);
    if (L->n * 2 > mask + 1) {                 /* keep the load factor below 1/2 */
        L->hbits++;
        free(L->ht);
        L->ht = xcalloc((size_t)1 << L->hbits, sizeof(uint32_t));
        mask = ((size_t)1 << L->hbits) - 1;
        for (size_t i = 0; i < L->n; i++) {
            size_t g = (size_t)((L->keys[i] * GOLD) >> (64 - L->hbits));
            while (L->ht[g]) g = (g + 1) & mask;
            L->ht[g] = (uint32_t)(i + 1);
        }
    }
    return idx;
}

/* Target table := min(target, source shifted by d1 in n1 and increased by d2 in n2). */
static inline void a_merge(uint8_t *restrict tg, const uint8_t *restrict sr, int d1, int d2) {
    if (d1 && sr[aW - 1] != A_INF) die("method A: n1 overflow");
    int lim = aW - d1;
    for (int i = 0; i < lim; i++) {
        uint8_t v = (uint8_t)(sr[i] + d2);     /* sr[i] <= 200, d2 <= 1: no wrap */
        if (v > A_INF) v = A_INF;
        if (v < tg[i + d1]) tg[i + d1] = v;
    }
}

/* Front of (j-1,j,e).  Returns 1 iff the two internal consistency checks hold. */
static int method_a(int e, int j, Front *out, size_t *peak_out) {
    aE = e; aJ = j; aS = e - j;
    aN = (e + 1) * (e + 2) / 2;
    int nj = (j + 1) * (j + 2) / 2;
    aW = nj + 1;                               /* n1 = #{f = s} ranges over 0..nj */
    aK = aN - nj;

    ALayer *cur = &a_layers[0], *nxt = &a_layers[1];
    a_layer_begin(cur); a_layer_begin(nxt);
    size_t i0 = a_upsert(cur, A_FLAG);         /* before the first cell: (n1,n2) = (0,0) */
    cur->fr[i0 * (size_t)aW] = 0;
    cur->cnt[i0].lo = 1;
    size_t peak = 1;
    int t = 0;
    for (int a = aE; a >= 0; a--)
        for (int b = aE - a; b >= 0; b--, t++) {
            a_layer_clear(nxt);
            int sh = 4 * b;
            for (size_t i = 0; i < cur->n; i++) {
                uint64_t key = cur->keys[i];
                int old = (int)((key >> sh) & 15) - 1;          /* f(a+1,b), -1 if absent */
                int right = (int)((key >> (sh + 4)) & 15) - 1;  /* f(a,b+1), -1 if absent */
                uint64_t base = key & ~(15ULL << sh);
                {   /* cell (a,b) is a generator, i.e. not in T: f = -1 */
                    uint64_t nk = base & ~A_FLAG;
                    size_t k = a_upsert(nxt, nk);
                    a_merge(nxt->fr + k * (size_t)aW, cur->fr + i * (size_t)aW, 0, 0);
                    count_add(&nxt->cnt[k], &cur->cnt[i]);
                }
                {   /* cell (a,b) is in T */
                    int f = 1 + (old < right ? old : right);
                    if (f > aS + 1) f = aS + 1;
                    uint64_t nk = base | ((uint64_t)(f + 1) << sh);
                    size_t k = a_upsert(nxt, nk);
                    a_merge(nxt->fr + k * (size_t)aW, cur->fr + i * (size_t)aW, f == aS, f < aS);
                    count_add(&nxt->cnt[k], &cur->cnt[i]);
                }
            }
            if (nxt->n > peak) peak = nxt->n;
            ALayer *tmp = cur; cur = nxt; nxt = tmp;
        }
    if (t != aN) die("method A: cell count");

    /* Collect: total number of fillings, the S = empty state, best n2 per n1 over S != empty. */
    uint8_t best[128];
    if (aW > 128) die("method A: table too wide");
    memset(best, A_INF, (size_t)aW);
    Count total = {0, 0};
    int full_n1 = -1, full_n2 = -1;
    for (size_t i = 0; i < cur->n; i++) {
        count_add(&total, &cur->cnt[i]);
        const uint8_t *fr = cur->fr + i * (size_t)aW;
        if (cur->keys[i] & A_FLAG) {           /* T = everything, S = empty: excluded */
            for (int n1 = 0; n1 < aW; n1++)
                if (fr[n1] != A_INF) { full_n1 = n1; full_n2 = fr[n1]; }
        } else {
            for (int n1 = 0; n1 < aW; n1++)
                if (fr[n1] < best[n1]) best[n1] = fr[n1];
        }
    }
    /* Check 1: every one of the 2^N subsets was counted exactly once. */
    int total_ok = check(count_is_pow2(&total, aN),
                         "method A e=%d j=%d: fillings do not sum to 2^%d", e, j, aN);
    /* Check 2: for S = empty all h_d are 0, i.e. n1 = j+1 and n2 = C(e+2,2)-C(j+2,2). */
    int full_ok = check(full_n1 == aJ + 1 && full_n2 == aK,
                        "method A e=%d j=%d: wrong values for the empty set", e, j);

    /* Nondominated pairs (c1,c2) = (n1-(j+1), K-n2), scanning c1 from high to low. */
    int pc1[128], pc2[128], np = 0, bestc2 = -100000;
    for (int n1 = aW - 1; n1 >= 0; n1--)
        if (best[n1] != A_INF) {
            int c2 = aK - best[n1];
            if (c2 > bestc2) { pc1[np] = n1 - (aJ + 1); pc2[np] = c2; np++; bestc2 = c2; }
        }
    front_set_reversed(out, pc1, pc2, np);
    *peak_out = peak;
    return total_ok && full_ok;
}

/* ====================================================================================
 * 3. Method B: generator side, row-by-row bitmask DP (independent of the f-recurrence)
 *
 * Works with the order ideal X of all divisors of elements of S.  Row a = monomials with
 * x-exponent a.  For level t = 0..s+1 (degree e-t), R_t(a) is the bitmask over the
 * y-exponent b of the monomials x^a y^b z^(e-t-a-b) lying in X.  R_0(a) is the chosen set of
 * generators in row a, and
 *     R_t(a) = ( R_{t-1}(a) | R_{t-1}(a) >> 1 | R_{t-1}(a+1) ) & mask_t(a),
 * because m is in X iff m*z, m*y or m*x is in X.  Rows are chosen for a = e..0.  State
 * after row a: (R_0(a), ..., R_s(a)), packed with e+1 bits per level, plus a bit "some
 * generator chosen so far".  Per state: for each partial v1 = h_{j-1}-h_j the maximum
 * partial v2 = h_e-h_j, both accumulated directly from popcounts, and the number of
 * generator sets reaching the state.  Supported when (s+1)(e+1) <= 63 (key fits 64 bits).
 * ==================================================================================== */

#define B_NEG (-20000)           /* "v1 not reachable" marker */

static int bE, bJ, bS, bW, bOff, bFB;   /* e, j, s, table width, index of v1 = 0, bits per level */

typedef struct {
    uint64_t *keys;
    int16_t *val;      /* bW entries per state: val[v1 + bOff] = max v2, or about B_NEG */
    int16_t *lo, *hi;  /* occupied index range of val */
    Count *cnt;        /* number of generator sets reaching the state */
    size_t n, cap;     /* states in use, states allocated */
    size_t val_len;    /* int16 entries allocated for val */
    uint32_t *ht;
    int hbits;
} BLayer;

/* As in Method A, the two layers are reused by all runs; method_b_release() frees them. */
static BLayer b_layers[2];

static int method_b_supported(int e, int j) { return (e - j + 1) * (e + 1) <= 63; }

/* Make room for `cap` states at the current table width bW. */
static void b_layer_reserve(BLayer *L, size_t cap) {
    if (cap > L->cap) {
        L->cap = cap;
        L->keys = xrealloc(L->keys, cap * sizeof(uint64_t));
        L->lo = xrealloc(L->lo, cap * sizeof(int16_t));
        L->hi = xrealloc(L->hi, cap * sizeof(int16_t));
        L->cnt = xrealloc(L->cnt, cap * sizeof(Count));
    }
    if (L->cap * (size_t)bW > L->val_len) {
        L->val_len = L->cap * (size_t)bW;
        L->val = xrealloc(L->val, L->val_len * sizeof(int16_t));
    }
}
static void b_layer_clear(BLayer *L) {
    L->n = 0;
    memset(L->ht, 0, ((size_t)1 << L->hbits) * sizeof(uint32_t));
}
/* Empty the layer at the start of a run (bW may have changed since the last run). */
static void b_layer_begin(BLayer *L) {
    if (!L->ht) {
        L->hbits = 14;
        L->ht = xcalloc((size_t)1 << L->hbits, sizeof(uint32_t));
    }
    if (L->cap * (size_t)bW > L->val_len) {    /* old tables are dead: no need to copy them */
        free(L->val);
        L->val = NULL; L->val_len = 0;
    }
    b_layer_reserve(L, L->cap ? L->cap : (size_t)1 << 12);
    b_layer_clear(L);
}
static void method_b_release(void) {
    static const BLayer empty = {0};
    for (int i = 0; i < 2; i++) {
        BLayer *L = &b_layers[i];
        free(L->keys); free(L->val); free(L->lo); free(L->hi); free(L->cnt); free(L->ht);
        *L = empty;
    }
}

static size_t b_find_or_add(BLayer *L, uint64_t key) {
    size_t mask = ((size_t)1 << L->hbits) - 1;
    size_t h = (size_t)((key * GOLD) >> (64 - L->hbits));
    while (L->ht[h]) {
        if (L->keys[L->ht[h] - 1] == key) return L->ht[h] - 1;
        h = (h + 1) & mask;
    }
    if (L->n == L->cap) b_layer_reserve(L, L->cap * 2);
    size_t idx = L->n++;
    L->keys[idx] = key;
    int16_t *v = L->val + idx * (size_t)bW;
    for (int i = 0; i < bW; i++) v[i] = B_NEG;
    L->lo[idx] = (int16_t)bW; L->hi[idx] = -1;
    L->cnt[idx].lo = 0; L->cnt[idx].hi = 0;
    L->ht[h] = (uint32_t)(idx + 1);
    if (L->n * 2 > mask + 1) {
        L->hbits++;
        free(L->ht);
        L->ht = xcalloc((size_t)1 << L->hbits, sizeof(uint32_t));
        mask = ((size_t)1 << L->hbits) - 1;
        for (size_t i = 0; i < L->n; i++) {
            size_t g = (size_t)((L->keys[i] * GOLD) >> (64 - L->hbits));
            while (L->ht[g]) g = (g + 1) & mask;
            L->ht[g] = (uint32_t)(i + 1);
        }
    }
    return idx;
}

/* Front of (j-1,j,e).  Returns 1 iff the subset-count check holds. */
static int method_b(int e, int j, Front *out, size_t *peak_out) {
    if (!method_b_supported(e, j)) die("method B: key too wide");
    bE = e; bJ = j; bS = e - j;
    bFB = e + 1;
    int nj = (j + 1) * (j + 2) / 2, njm = j * (j + 1) / 2;
    bOff = nj;                                 /* v1 ranges over [-nj, njm] */
    bW = nj + njm + 1;
    int N = (e + 1) * (e + 2) / 2;

    BLayer *cur = &b_layers[0], *nxt = &b_layers[1];
    b_layer_begin(cur); b_layer_begin(nxt);
    size_t i0 = b_find_or_add(cur, 0);         /* before the first row: (v1,v2) = (0,0) */
    cur->val[i0 * (size_t)bW + bOff] = 0;
    cur->lo[i0] = cur->hi[i0] = (int16_t)bOff;
    cur->cnt[i0].lo = 1;
    uint64_t fmask = ((uint64_t)1 << bFB) - 1;
    size_t peak = 1;
    for (int a = bE; a >= 0; a--) {
        b_layer_clear(nxt);
        uint32_t nch = 1u << (bE - a + 1);     /* number of generator subsets of row a */
        uint32_t lm[16];                       /* lm[t] = mask of row a at level t */
        for (int t = 0; t <= bS + 1; t++) {
            int len = bE - t - a + 1;
            lm[t] = len > 0 ? ((1u << len) - 1) : 0;
        }
        for (size_t i = 0; i < cur->n; i++) {
            uint64_t key = cur->keys[i];
            uint32_t P[16];                    /* P[t] = R_t(a+1) */
            for (int t = 0; t <= bS; t++) P[t] = (uint32_t)((key >> (t * bFB)) & fmask);
            uint64_t flag = key >> 63;
            for (uint32_t x = 0; x < nch; x++) {
                uint32_t R[16];                /* R[t] = R_t(a) */
                R[0] = x;
                for (int t = 1; t <= bS + 1; t++)
                    R[t] = (R[t - 1] | (R[t - 1] >> 1) | P[t - 1]) & lm[t];
                int d1 = popcount32(R[bS + 1]) - popcount32(R[bS]);   /* row part of h_{j-1}-h_j */
                int d2 = popcount32(R[0]) - popcount32(R[bS]);        /* row part of h_e-h_j */
                uint64_t nk = 0;
                for (int t = 0; t <= bS; t++) nk |= (uint64_t)R[t] << (t * bFB);
                if (flag || x) nk |= 1ULL << 63;
                size_t k = b_find_or_add(nxt, nk);
                int16_t *tg = nxt->val + k * (size_t)bW;
                const int16_t *sr = cur->val + i * (size_t)bW;
                int lo = cur->lo[i], hi = cur->hi[i];
                if (lo + d1 < 0 || hi + d1 >= bW) die("method B: v1 out of range");
                for (int q = lo; q <= hi; q++) {
                    int16_t v = (int16_t)(sr[q] + d2);
                    if (v > tg[q + d1]) tg[q + d1] = v;
                }
                if (lo + d1 < nxt->lo[k]) nxt->lo[k] = (int16_t)(lo + d1);
                if (hi + d1 > nxt->hi[k]) nxt->hi[k] = (int16_t)(hi + d1);
                count_add(&nxt->cnt[k], &cur->cnt[i]);
            }
        }
        if (nxt->n > peak) peak = nxt->n;
        BLayer *tmp = cur; cur = nxt; nxt = tmp;
    }

    int16_t best[512];
    if (bW > 512) die("method B: table too wide");
    for (int i = 0; i < bW; i++) best[i] = B_NEG;
    Count total = {0, 0};
    for (size_t i = 0; i < cur->n; i++) {
        count_add(&total, &cur->cnt[i]);
        if (!(cur->keys[i] >> 63)) continue;   /* S = empty: excluded */
        const int16_t *v = cur->val + i * (size_t)bW;
        for (int q = 0; q < bW; q++)
            if (v[q] > best[q]) best[q] = v[q];
    }
    int total_ok = check(count_is_pow2(&total, N),
                         "method B e=%d j=%d: generator sets do not sum to 2^%d", e, j, N);

    int pc1[512], pc2[512], np = 0, bestc2 = -100000;
    for (int q = bW - 1; q >= 0; q--)
        if (best[q] > -10000) {
            if (best[q] > bestc2) { pc1[np] = q - bOff; pc2[np] = best[q]; np++; bestc2 = best[q]; }
        }
    front_set_reversed(out, pc1, pc2, np);
    *peak_out = peak;
    return total_ok;
}

/* ====================================================================================
 * 4. Brute force straight from the divisibility definition (e <= 6)
 *
 * Generators g_0..g_{N-1} = all monomials of degree e; S is a bitmask over them.  For every
 * monomial m of degree d < e, U[d][m] is the mask of generators divisible by m, so
 * h_d(S) = #{m : S & U[d][m] != 0} and h_e(S) = |S|.  No recurrence, no complement.
 * ==================================================================================== */

#define BRUTE_EMAX 6

static Front frontA[EMAX + 1][EMAX + 1];     /* Method A fronts, filled in main() */

static void brute_force(int e) {
    if (e < 2 || e > BRUTE_EMAX) die("brute force: bad e");
    int ga[28], gb[28], gc[28], N = 0;
    for (int a = 0; a <= e; a++)
        for (int b = 0; a + b <= e; b++) { ga[N] = a; gb[N] = b; gc[N] = e - a - b; N++; }
    uint64_t U[BRUTE_EMAX][28];
    int nd[BRUTE_EMAX];
    for (int d = 0; d < e; d++) {
        nd[d] = 0;
        for (int a = 0; a <= d; a++)
            for (int b = 0; a + b <= d; b++) {
                int c = d - a - b;
                uint64_t u = 0;
                for (int g = 0; g < N; g++)
                    if (ga[g] >= a && gb[g] >= b && gc[g] >= c) u |= 1ULL << g;
                U[d][nd[d]++] = u;
            }
    }
    /* seen[j][c1+64][c2+64] = 1 iff some S has (h_{j-1}-h_j, h_e-h_j) = (c1,c2) */
    static uint8_t seen[BRUTE_EMAX][128][128];
    memset(seen, 0, sizeof seen);
    uint64_t tot = 1ULL << N, nonuni = 0, hibi = 0, count = 0;
    int h[BRUTE_EMAX + 1];
    for (uint64_t S = 1; S < tot; S++) {
        for (int d = 0; d < e; d++) {
            int c = 0;
            const uint64_t *u = U[d];
            for (int m = 0; m < nd[d]; m++) c += (S & u[m]) != 0;
            h[d] = c;
        }
        h[e] = popcount64(S);
        for (int j = 1; j < e; j++) seen[j][h[j - 1] - h[j] + 64][h[e] - h[j] + 64] = 1;
        /* nonunimodal: i < j < k with h_i > h_j < h_k */
        int bad = 0;
        for (int j = 1; j < e && !bad; j++) {
            int l = 0, r = 0;
            for (int i = 0; i < j; i++) if (h[i] > h[j]) l = 1;
            for (int k = j + 1; k <= e; k++) if (h[k] > h[j]) r = 1;
            bad = l & r;
        }
        nonuni += (uint64_t)bad;
        /* Hibi: h_i <= h_j for i <= j <= e-i */
        int hb = 0;
        for (int i = 0; 2 * i <= e; i++)
            for (int j = i; j <= e - i; j++) if (h[i] > h[j]) hb = 1;
        hibi += (uint64_t)hb;
        count++;
    }
    check(count == tot - 1, "brute e=%d: visited a wrong number of sets", e);
    check(nonuni == 0, "brute e=%d: %llu nonunimodal h-vectors", e, (unsigned long long)nonuni);
    check(hibi == 0, "brute e=%d: %llu violations of Hibi's inequalities", e,
          (unsigned long long)hibi);
    int all_equal = 1;
    for (int j = 1; j < e; j++) {
        int pc1[128], pc2[128], np = 0, best = -1000;
        for (int x = 127; x >= 0; x--) {
            int top = -1000;
            for (int y = 127; y >= 0; y--) if (seen[j][x][y]) { top = y - 64; break; }
            if (top > best) { pc1[np] = x - 64; pc2[np] = top; np++; best = top; }
        }
        Front fb;
        front_set_reversed(&fb, pc1, pc2, np);
        if (!check(front_equal(&fb, &frontA[e][j]), "brute e=%d j=%d: front differs from method A", e, j))
            all_equal = 0;
    }
    printf("C e=%d: nonempty sets=%llu  nonunimodal=%llu  hibi_violations=%llu  fronts j=1..%d == A: %s\n",
           e, (unsigned long long)count, (unsigned long long)nonuni, (unsigned long long)hibi,
           e - 1, all_equal ? "yes" : "NO");
    fflush(stdout);
}

/* ====================================================================================
 * 5. Positive control: the Boij-Zanello set of degree 12, by naive divisor counting
 *
 * S = all monomials of degree 12 with x-exponent <= 2, together with x^6 y^3 z^3.
 * ==================================================================================== */

static void boij_zanello_control(void) {
    enum { D = 12 };
    static const int expected[D + 1] = {1, 3, 6, 10, 15, 21, 28, 33, 36, 37, 36, 36, 37};
    int ga[64], gb[64], gc[64], n = 0;
    for (int a = 0; a <= 2; a++)
        for (int b = 0; a + b <= D; b++) { ga[n] = a; gb[n] = b; gc[n] = D - a - b; n++; }
    ga[n] = 6; gb[n] = 3; gc[n] = 3; n++;
    int h[D + 1], same = 1;
    for (int d = 0; d <= D; d++) {
        h[d] = 0;
        for (int a = 0; a <= d; a++)
            for (int b = 0; a + b <= d; b++) {
                int c = d - a - b, divides = 0;
                for (int g = 0; g < n && !divides; g++)
                    if (a <= ga[g] && b <= gb[g] && c <= gc[g]) divides = 1;
                h[d] += divides;
            }
        if (h[d] != expected[d]) same = 0;
    }
    printf("D Boij-Zanello set: %d generators, h-vector = (", n);
    for (int d = 0; d <= D; d++) printf("%s%d", d ? "," : "", h[d]);
    printf(")\n");
    check(same, "Boij-Zanello h-vector differs from (1,3,6,10,15,21,28,33,36,37,36,36,37)");
    check(h[9] > h[10] && h[10] < h[12], "Boij-Zanello h-vector is not nonunimodal at (9,10,12)");
    /* Consistency with Method A: the pair realised by this set must lie under the front. */
    for (int j = 1; j < D; j++)
        check(front_dominates(&frontA[D][j], h[j - 1] - h[j], h[D] - h[j]),
              "Boij-Zanello pair (%d,%d) for j=%d is not dominated by method A's front",
              h[j - 1] - h[j], h[D] - h[j], j);
    printf("D pair for (9,10,12) realised by this set: (%d,%d)\n", h[9] - h[10], h[12] - h[10]);
}

/* ====================================================================================
 * 6. Driver
 * ==================================================================================== */

static int b_confirmed[EMAX + 1][EMAX + 1];   /* Method B ran, counted 2^N sets, and equals A */

static void run_b_case(int e, int j) {
    Front fb;
    size_t peak;
    int count_ok = method_b(e, j, &fb, &peak);
    int equal = check(front_equal(&fb, &frontA[e][j]),
                      "method B e=%d j=%d: front differs from method A", e, j);
    b_confirmed[e][j] = count_ok && equal;
    printf("B e=%2d j=%2d  peak_states=%-8zu sets=2^%d: %s  front == A: %s\n", e, j, peak,
           (e + 1) * (e + 2) / 2, count_ok ? "ok" : "FAIL", equal ? "yes" : "NO");
    fflush(stdout);
}

int main(int argc, char **argv) {
    int with_e6 = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--e6")) with_e6 = 1;
        else { printf("usage: pure3_check [--e6]\n"); return 2; }
    }
    printf("pure3_check: unimodality of pure O-sequences in 3 variables, socle degree <= 11\n");
    printf("notation: front of (j-1,j,e) = nondominated (c1,c2) = (h_{j-1}-h_j, h_e-h_j)\n\n");

    /* ---- A: exact fronts for all e = 2..12, j = 1..e-1 ---- */
    printf("== A. Method A (complement-side cell DP): all e = 2..%d, j = 1..e-1 ==\n", EMAX);
    for (int e = 2; e <= EMAX; e++)
        for (int j = 1; j < e; j++) {
            size_t peak;
            int ok = method_a(e, j, &frontA[e][j], &peak);
            printf("A e=%2d j=%2d  peak_states=%-8zu fillings=2^%d: %s  front_points=%d\n", e, j,
                   peak, (e + 1) * (e + 2) / 2, ok ? "ok" : "FAIL", frontA[e][j].n);
            fflush(stdout);
        }
    method_a_release();
    /* Controls on A's fronts: (0,0) is realised (S = one monomial has h = (1,..,1)), and
     * Hibi's theorem forces c1 <= 0 whenever 2j <= e+1. */
    for (int e = 2; e <= EMAX; e++)
        for (int j = 1; j < e; j++) {
            check(front_dominates(&frontA[e][j], 0, 0), "A e=%d j=%d: front does not dominate (0,0)", e, j);
            if (2 * j <= e + 1)
                check(front_max_c1(&frontA[e][j]) <= 0, "A e=%d j=%d: contradicts Hibi (c1 > 0)", e, j);
        }
    printf("A controls: every front dominates (0,0); max c1 <= 0 whenever 2j <= e+1 (Hibi)\n\n");

    /* ---- B: second method wherever its key fits (e <= 11), plus the control case (12,10) ---- */
    printf("== B. Method B (generator-side row DP), compared with A ==\n");
    for (int e = 2; e <= 11; e++)
        for (int j = 1; j < e; j++)
            if (method_b_supported(e, j)) run_b_case(e, j);
    run_b_case(12, 10);
    method_b_release();
    /* The cases that must have been confirmed by B (a skipped case is a failure). */
    for (int e = 2; e <= 7; e++)
        for (int j = 1; j < e; j++) check(b_confirmed[e][j], "B did not confirm required case e=%d j=%d", e, j);
    for (int j = 6; j <= 9; j++) check(b_confirmed[10][j], "B did not confirm required case e=10 j=%d", j);
    for (int j = 7; j <= 10; j++) check(b_confirmed[11][j], "B did not confirm required case e=11 j=%d", j);
    check(b_confirmed[12][10], "B did not confirm the control case e=12 j=10");
    printf("B coverage (j values confirmed, per e):");
    for (int e = 2; e <= EMAX; e++) {
        int lo = 0, hi = 0;
        for (int j = 1; j < e; j++)
            if (b_confirmed[e][j]) { if (!lo) lo = j; hi = j; }
        if (lo) printf(" e=%d:%d..%d", e, lo, hi);
        else printf(" e=%d:none", e);
    }
    printf("\n\n");

    /* ---- C: brute force ---- */
    printf("== C. Brute force from the divisibility definition, all nonempty S ==\n");
    for (int e = 2; e <= 5; e++) brute_force(e);
    if (with_e6) brute_force(6);
    else printf("C e=6: skipped (run with --e6)\n");
    printf("\n");

    /* ---- D: positive control at degree 12 ---- */
    printf("== D. Positive control (degree 12) ==\n");
    boij_zanello_control();
    check(front_dominates(&frontA[12][10], 1, 1), "front (9,10,12) has no pair >= (1,1)");
    printf("D fronts with a pair >= (1,1), e <= %d:", EMAX);
    int n_hits = 0;
    for (int e = 2; e <= EMAX; e++)
        for (int j = 1; j < e; j++)
            if (front_dominates(&frontA[e][j], 1, 1)) {
                printf(" (%d,%d,%d)", j - 1, j, e);
                n_hits++;
                check(e == 12 && j == 10, "unexpected front with a pair >= (1,1): (%d,%d,%d)", j - 1, j, e);
            }
    printf("%s\n", n_hits ? "" : " none");
    check(n_hits == 1, "expected exactly one front with a pair >= (1,1) for e <= 12, found %d", n_hits);
    printf("D front (9,10,12):");
    front_print(&frontA[12][10]);
    printf("\n\n");

    /* ---- E: main assertion ---- */
    printf("== E. Main assertion: no front (j-1,j,e) with e <= 11 contains a pair >= (1,1) ==\n");
    int n_fronts = 0, n_bad = 0;
    for (int e = 2; e <= 11; e++)
        for (int j = 1; j < e; j++) {
            n_fronts++;
            if (!check(!front_dominates(&frontA[e][j], 1, 1),
                       "front (%d,%d,%d) contains a pair >= (1,1)", j - 1, j, e))
                n_bad++;
        }
    printf("E fronts checked: %d (e = 2..11, j = 1..e-1), containing a pair >= (1,1): %d\n",
           n_fronts, n_bad);
    printf("E full fronts for e = 10 and e = 11 (method A).  Second confirmation per case:\n");
    printf("E   [B] = equal front from method B;  [H] = 2j <= e+1, where Hibi's theorem gives c1 <= 0\n");
    for (int e = 10; e <= 11; e++)
        for (int j = 1; j < e; j++) {
            int hib = (2 * j <= e + 1);
            check(b_confirmed[e][j] || hib, "e=%d j=%d has neither a B confirmation nor the Hibi range", e, j);
            printf("FRONT e=%d j=%d %s%s :", e, j, b_confirmed[e][j] ? "[B]" : "", hib ? "[H]" : "");
            front_print(&frontA[e][j]);
            printf("\n");
        }
    printf("\n");

    printf("checks run: %d, failed: %d\n", n_checks, n_failed);
    if (n_failed) {
        printf("SOME CHECKS FAILED\n");
        return 1;
    }
    printf("ALL CHECKS PASSED\n");
    return 0;
}
