#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

#define MAX_N 192
#define MAX_WORDS 3

typedef struct { uint64_t w[MAX_WORDS]; } Vec;
typedef struct { uint64_t lo, hi; } Syn128;
typedef struct { Syn128 syn; uint32_t mask; } Entry;

static inline void v_zero(Vec *v) { v->w[0]=v->w[1]=v->w[2]=0; }
static inline void v_xor(Vec *a, const Vec *b) { a->w[0]^=b->w[0]; a->w[1]^=b->w[1]; a->w[2]^=b->w[2]; }
static inline int v_iszero(const Vec *v) { return (v->w[0]|v->w[1]|v->w[2]) == 0; }
static inline int v_pop(const Vec *v) { return __builtin_popcountll(v->w[0]) + __builtin_popcountll(v->w[1]) + __builtin_popcountll(v->w[2]); }
static inline void v_set(Vec *v, int bit) { v->w[bit>>6] |= (1ULL << (bit&63)); }
static inline int v_get(const Vec *v, int bit) { return (v->w[bit>>6] >> (bit&63)) & 1; }
static inline int v_lead(const Vec *v) {
    if (v->w[2]) return 128 + 63 - __builtin_clzll(v->w[2]);
    if (v->w[1]) return 64 + 63 - __builtin_clzll(v->w[1]);
    if (v->w[0]) return 63 - __builtin_clzll(v->w[0]);
    return -1;
}

static int echelon(const Vec *rows, int m, Vec *basis, int *pivs) {
    int r = 0;
    for (int i = 0; i < m; i++) {
        Vec v = rows[i];
        for (int j = 0; j < r; j++) if (v_get(&v, pivs[j])) v_xor(&v, &basis[j]);
        int ld = v_lead(&v);
        if (ld >= 0) { basis[r] = v; pivs[r] = ld; r++; }
    }
    return r;
}

static int in_span(Vec v, const Vec *basis, const int *pivs, int r) {
    for (int j = 0; j < r; j++) if (v_get(&v, pivs[j])) v_xor(&v, &basis[j]);
    return v_iszero(&v);
}

static inline int syn_lt(Syn128 a, Syn128 b) { return (a.hi != b.hi) ? (a.hi < b.hi) : (a.lo < b.lo); }
static inline int syn_eq(Syn128 a, Syn128 b) { return a.hi == b.hi && a.lo == b.lo; }
static inline Syn128 syn_xor(Syn128 a, Syn128 b) { return (Syn128){a.lo ^ b.lo, a.hi ^ b.hi}; }
static int cmp_entry(const void *pa, const void *pb) {
    Syn128 a = ((const Entry*)pa)->syn, b = ((const Entry*)pb)->syn;
    if (a.hi != b.hi) return (a.hi > b.hi) - (a.hi < b.hi);
    return (a.lo > b.lo) - (a.lo < b.lo);
}

// Global state for 8-thread w<=8 exact cyclic-symmetry MITM
static int G_N, G_M, G_L, G_MC, G_SR, G_MAXW;
static Syn128 G_COL[MAX_N];
static Vec G_SBASIS[MAX_N];
static int G_SPIVS[MAX_N];
static Entry *G_TBL;
static size_t G_NT;
static volatile int G_FOUND = 0;
static Vec G_WITNESS;
static pthread_mutex_t G_MTX = PTHREAD_MUTEX_INITIALIZER;

static inline void check_syn(Syn128 ts, Vec va) {
    size_t lo = 0, hi = G_NT;
    while (lo < hi) { size_t mid = (lo + hi) >> 1; if (syn_lt(G_TBL[mid].syn, ts)) lo = mid + 1; else hi = mid; }
    while (lo < G_NT && syn_eq(G_TBL[lo].syn, ts)) {
        uint32_t msk = G_TBL[lo].mask;
        Vec v = va;
        int i0 = msk & 0xFF, i1 = (msk >> 8) & 0xFF, i2 = (msk >> 16) & 0xFF;
        if (i0 < G_N) v.w[i0>>6] ^= (1ULL << (i0&63));
        if (i1 < G_N) v.w[i1>>6] ^= (1ULL << (i1&63));
        if (i2 < G_N) v.w[i2>>6] ^= (1ULL << (i2&63));
        int pop = v_pop(&v);
        if (pop > 0 && pop <= G_MAXW && !in_span(v, G_SBASIS, G_SPIVS, G_SR)) {
            pthread_mutex_lock(&G_MTX);
            if (!G_FOUND) { G_FOUND = 1; G_WITNESS = v; }
            pthread_mutex_unlock(&G_MTX);
            return;
        }
        lo++;
    }
}

typedef struct { int tid; int nt; } WArg;
static void *mitm_worker(void *arg) {
    WArg *wa = (WArg*)arg;
    // Distribute (b, i) pairs across threads!
    long long task = 0;
    for (int b = 0; b < G_M && !G_FOUND; b++) {
        int p0 = b * G_L;
        Vec v0; v_zero(&v0); v_set(&v0, p0);
        Syn128 s0 = G_COL[p0];
        if (wa->tid == 0) check_syn(s0, v0);
        for (int i = p0 + 1; i < G_N && !G_FOUND; i++) {
            if ((task++ % wa->nt) != wa->tid) continue;
            Vec v1 = v0; v_set(&v1, i);
            Syn128 s1 = syn_xor(s0, G_COL[i]);
            check_syn(s1, v1);
            for (int j = i + 1; j < G_N && !G_FOUND; j++) {
                Vec v2 = v1; v_set(&v2, j);
                Syn128 s2 = syn_xor(s1, G_COL[j]);
                check_syn(s2, v2);
                for (int k = j + 1; k < G_N && !G_FOUND; k++) {
                    Vec v3 = v2; v_set(&v3, k);
                    Syn128 s3 = syn_xor(s2, G_COL[k]);
                    check_syn(s3, v3);
                    if (G_MAXW >= 8) {
                        for (int l = k + 1; l < G_N && !G_FOUND; l++) {
                            Vec v4 = v3; v_set(&v4, l);
                            check_syn(syn_xor(s3, G_COL[l]), v4);
                        }
                    }
                }
            }
        }
    }
    return NULL;
}

static int run_cert(const Vec *chk, int mc, const Vec *stab, int ms, int n, int L, int max_w, const char *label) {
    G_N = n; G_L = L; G_M = n / L; G_MC = mc; G_MAXW = max_w; G_FOUND = 0;
    for (int c = 0; c < n; c++) {
        uint64_t lo = 0, hi = 0;
        for (int r = 0; r < mc; r++) if (v_get(&chk[r], c)) { if (r < 64) lo |= (1ULL << r); else hi |= (1ULL << (r - 64)); }
        G_COL[c] = (Syn128){lo, hi};
    }
    G_SR = echelon(stab, ms, G_SBASIS, G_SPIVS);
    size_t cap = 1 + (size_t)n + (size_t)n*(n-1)/2 + (size_t)n*(n-1)*(n-2)/6 + 16;
    G_TBL = (Entry*)malloc(cap * sizeof(Entry));
    G_NT = 0;
    G_TBL[G_NT++] = (Entry){{0ULL, 0ULL}, 0xFFFFFFU};
    for (int i = 0; i < n; i++) G_TBL[G_NT++] = (Entry){G_COL[i], (uint32_t)i | 0xFFFF00U};
    for (int i = 0; i < n; i++) for (int j = i+1; j < n; j++)
        G_TBL[G_NT++] = (Entry){syn_xor(G_COL[i], G_COL[j]), (uint32_t)i | ((uint32_t)j<<8) | 0xFF0000U};
    for (int i = 0; i < n; i++) {
        Syn128 si = G_COL[i];
        for (int j = i+1; j < n; j++) {
            Syn128 sij = syn_xor(si, G_COL[j]);
            for (int k = j+1; k < n; k++)
                G_TBL[G_NT++] = (Entry){syn_xor(sij, G_COL[k]), (uint32_t)i | ((uint32_t)j<<8) | ((uint32_t)k<<16)};
        }
    }
    qsort(G_TBL, G_NT, sizeof(Entry), cmp_entry);
    pthread_t th[8]; WArg args[8];
    for (int t = 0; t < 8; t++) { args[t] = (WArg){t, 8}; pthread_create(&th[t], NULL, mitm_worker, &args[t]); }
    for (int t = 0; t < 8; t++) pthread_join(th[t], NULL);
    free(G_TBL);
    if (G_FOUND) {
        printf("[%s] FOUND logical of weight %d! support:", label, v_pop(&G_WITNESS));
        for (int c = 0; c < n; c++) if (v_get(&G_WITNESS, c)) printf(" %d", c);
        printf("\n");
    } else {
        printf("[%s] CERTIFIED EXACT: ZERO logicals of weight <= %d (so distance >= %d)!\n", label, max_w, max_w + 1);
    }
    fflush(stdout);
    return G_FOUND;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "Usage: %s <matrix_txt> <max_w>\n", argv[0]); return 1; }
    FILE *f = fopen(argv[1], "r");
    int n, mc, L;
    if (fscanf(f, "%d %d %d", &n, &mc, &L) != 3) return 1;
    Vec HX[MAX_N], HZ[MAX_N];
    for (int r = 0; r < mc; r++) {
        v_zero(&HX[r]);
        for (int c = 0; c < n; c++) { int x; if (fscanf(f, "%d", &x) != 1) return 1; if (x) v_set(&HX[r], c); }
    }
    for (int r = 0; r < mc; r++) {
        v_zero(&HZ[r]);
        for (int c = 0; c < n; c++) { int x; if (fscanf(f, "%d", &x) != 1) return 1; if (x) v_set(&HZ[r], c); }
    }
    fclose(f);
    int max_w = atoi(argv[2]);
    printf("Certifying %s (n=%d, mc=%d, L=%d) up to weight <= %d...\n", argv[1], n, mc, L, max_w);
    run_cert(HZ, mc, HX, mc, n, L, max_w, "X-logicals (d_X)");
    run_cert(HX, mc, HZ, mc, n, L, max_w, "Z-logicals (d_Z)");
    return 0;
}
