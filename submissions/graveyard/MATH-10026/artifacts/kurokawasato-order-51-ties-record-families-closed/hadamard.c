// Local search for large |det| over n x n sign matrices, n <= 64. Keeps A and its inverse: flipping a_ij multiplies det
// by r_ij = 1 - 2 a_ij (A^-1)_ji, so every single flip is scored in O(1); two flips at (i1,j1), (i2,j2) score as the 2x2
// determinant r1 r2 - d1 d2 (A^-1)_{j1 i2} (A^-1)_{j2 i1} with d = -2a. An accepted flip is a Sherman-Morrison update,
// O(n^2), and the inverse is refactored exactly every few thousand accepted flips.
// Flips inside one row (or column) form a rank-one change: their ratio is 1 + sum (r_ij - 1), so at a single-flip local
// maximum no set of flips in one row or column helps. The pair move therefore uses two different rows and columns.
// hadamard <seconds> <threads> <seed> <out-prefix> <save-above-log10> <start files...>
// env: MODE=sa|tabu, T=hi,lo (natural-log units), CYCLE=steps per anneal cycle, PAIR=probability of a pair proposal,
//      KICK=lo,hi random flips applied to the elite before each new cycle
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define N 64
static int n, nstart;
static int8_t starts[16][N][N];
static time_t deadline;
static const char *prefix;
static double save_above, Thi = 0.05, Tlo = 0.004, pair_p = 0.3, cycle = 2e7;
static int kick_lo = 4, kick_hi = 40, tabu_mode;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static double global_best = -1e300;

typedef struct {
    int id;
    uint64_t rng;
    int8_t a[N][N], best[N][N];
    double inv[N][N], ld, bld;
    long long props, acc, since;
} W;

static uint64_t rnd(W *w) {
    uint64_t x = w->rng;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    w->rng = x;
    return x * 0x2545F4914F6CDD1Dull;
}
static double unif(W *w) { return (rnd(w) >> 11) * (1.0 / 9007199254740992.0); }

// exact refactor: LU with partial pivoting, returns log|det| (or -inf) and fills the inverse
static double refactor(W *w) {
    double lu[N][N], inv[N][N];
    int piv[N];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) lu[i][j] = w->a[i][j];
    double ld = 0;
    for (int k = 0; k < n; k++) {
        int p = k;
        for (int r = k + 1; r < n; r++) if (fabs(lu[r][k]) > fabs(lu[p][k])) p = r;
        if (fabs(lu[p][k]) < 1e-12) return -INFINITY;
        piv[k] = p;
        if (p != k) for (int j = 0; j < n; j++) { double t = lu[k][j]; lu[k][j] = lu[p][j]; lu[p][j] = t; }
        ld += log(fabs(lu[k][k]));
        for (int r = k + 1; r < n; r++) {
            double g = lu[r][k] /= lu[k][k];
            for (int j = k + 1; j < n; j++) lu[r][j] -= g * lu[k][j];
        }
    }
    for (int c = 0; c < n; c++) {
        double x[N];
        for (int i = 0; i < n; i++) x[i] = i == c;
        for (int k = 0; k < n; k++) if (piv[k] != k) { double t = x[k]; x[k] = x[piv[k]]; x[piv[k]] = t; }
        for (int i = 0; i < n; i++) for (int k = 0; k < i; k++) x[i] -= lu[i][k] * x[k];
        for (int i = n - 1; i >= 0; i--) {
            for (int k = i + 1; k < n; k++) x[i] -= lu[i][k] * x[k];
            x[i] /= lu[i][i];
        }
        for (int i = 0; i < n; i++) inv[i][c] = x[i];
    }
    memcpy(w->inv, inv, sizeof inv);
    w->ld = ld;
    w->since = 0;
    return ld;
}

static inline double ratio1(W *w, int i, int j) { return 1.0 - 2.0 * w->a[i][j] * w->inv[j][i]; }

static inline double ratio2(W *w, int i1, int j1, int i2, int j2) {
    double d1 = -2.0 * w->a[i1][j1], d2 = -2.0 * w->a[i2][j2];
    return (1 + d1 * w->inv[j1][i1]) * (1 + d2 * w->inv[j2][i2]) - d1 * d2 * w->inv[j1][i2] * w->inv[j2][i1];
}

static void flip(W *w, int i, int j) {
    double d = -2.0 * w->a[i][j], r = 1 + d * w->inv[j][i];
    double col[N], row[N];
    for (int k = 0; k < n; k++) col[k] = w->inv[k][i] * d / r, row[k] = w->inv[j][k];
    for (int k = 0; k < n; k++) {
        double c = col[k];
        double *dst = w->inv[k];
        for (int l = 0; l < n; l++) dst[l] -= c * row[l];
    }
    w->a[i][j] = -w->a[i][j];
    w->ld += log(fabs(r));
    if (++w->since >= 3000) refactor(w);
}

static void save(int8_t a[N][N], double l10, const char *tag) {
    char path[512];
    snprintf(path, sizeof path, "%s-%s-%.8f.txt", prefix, tag, l10);
    FILE *fp = fopen(path, "w");
    if (!fp) return;
    for (int i = 0; i < n; i++) { for (int j = 0; j < n; j++) fprintf(fp, "%s%d", j ? " " : "", a[i][j]); fputc('\n', fp); }
    fclose(fp);
}

static void report(W *w, int cyc, double cbest) {
    pthread_mutex_lock(&mu);
    int better = w->bld > global_best + 1e-9;
    if (better) global_best = w->bld;
    double l10 = w->bld / log(10.0);
    printf("t%d cycle %d cycle-best %.10f thread-best %.10f acc %.4f%s\n", w->id, cyc, cbest / log(10.0), l10,
           w->props ? (double)w->acc / w->props : 0, better ? "  NEW" : "");
    fflush(stdout);
    if (better && l10 > save_above) save(w->best, l10, "best");
    pthread_mutex_unlock(&mu);
}

// random row and column permutation plus sign normalisation (every row and column an even number of -1s); |det| and
// the flip landscape are invariant, so this only decorrelates the replicas
static void scramble(W *w, int8_t src[N][N]) {
    int pr[N], pc[N];
    for (int i = 0; i < n; i++) pr[i] = pc[i] = i;
    for (int i = n - 1; i > 0; i--) { int k = rnd(w) % (i + 1), t = pr[i]; pr[i] = pr[k]; pr[k] = t; }
    for (int i = n - 1; i > 0; i--) { int k = rnd(w) % (i + 1), t = pc[i]; pc[i] = pc[k]; pc[k] = t; }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) w->a[i][j] = src[pr[i]][pc[j]];
    for (int i = 0; i < n; i++) {
        int neg = 0;
        for (int j = 0; j < n; j++) neg += w->a[i][j] < 0;
        if (neg & 1) for (int j = 0; j < n; j++) w->a[i][j] = -w->a[i][j];
    }
    for (int j = 0; j < n; j++) {
        int neg = 0;
        for (int i = 0; i < n; i++) neg += w->a[i][j] < 0;
        if (neg & 1) for (int i = 0; i < n; i++) w->a[i][j] = -w->a[i][j];
    }
}

static void keep(W *w) { w->bld = w->ld; memcpy(w->best, w->a, sizeof w->a); }

static void anneal_cycle(W *w, double *cbest) {
    long long steps = (long long)cycle;
    double lhi = log(Thi), llo = log(Tlo), T = Thi;
    *cbest = w->ld;
    for (long long s = 0; s < steps; s++) {
        if ((s & 1023) == 0) {
            T = exp(lhi + (llo - lhi) * (double)s / steps);
            if ((s & 0xFFFFF) == 0 && time(NULL) >= deadline) return;
        }
        w->props++;
        if (unif(w) >= pair_p) {
            int i = rnd(w) % n, j = rnd(w) % n;
            double r = fabs(ratio1(w, i, j));
            if (r >= 1 || unif(w) < pow(r, 1.0 / T)) {
                flip(w, i, j);
                w->acc++;
            } else continue;
        } else {
            int i1 = rnd(w) % n, j1 = rnd(w) % n, i2 = rnd(w) % (n - 1), j2 = rnd(w) % (n - 1);
            i2 += i2 >= i1; j2 += j2 >= j1;
            double r = fabs(ratio2(w, i1, j1, i2, j2));
            if (r >= 1 || unif(w) < pow(r, 1.0 / T)) {
                flip(w, i1, j1);
                flip(w, i2, j2);
                w->acc++;
            } else continue;
        }
        if (w->ld > *cbest) *cbest = w->ld;
        if (w->ld > w->bld + 1e-10) {
            refactor(w);
            if (w->ld > w->bld + 1e-10) keep(w);
        }
    }
}

// steepest single flip with a tabu tenure; every 64 steps without progress a full rank-two scan picks the best pair
static void tabu_cycle(W *w, double *cbest) {
    static __thread int until[N][N];
    long long it = 0, iters = (long long)(cycle / 200);
    memset(until, 0, sizeof until);
    *cbest = w->ld;
    long long stale = 0;
    for (; it < iters; it++) {
        if ((it & 255) == 0 && time(NULL) >= deadline) return;
        int bi = -1, bj = -1;
        double br = -1;
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) {
            double r = fabs(ratio1(w, i, j));
            int asp = w->ld + log(r) > w->bld + 1e-10;
            if ((until[i][j] <= it || asp) && r > br) br = r, bi = i, bj = j;
        }
        w->props += n * n;
        if (bi < 0) continue;
        flip(w, bi, bj);
        w->acc++;
        until[bi][bj] = it + 20 + rnd(w) % 60;
        if (w->ld > *cbest + 1e-12) { *cbest = w->ld; stale = 0; } else stale++;
        if (w->ld > w->bld + 1e-10) { refactor(w); if (w->ld > w->bld + 1e-10) keep(w); }
        if (stale && stale % 64 == 0) {
            double bp = -1; int p[4] = {0};
            for (int i1 = 0; i1 < n; i1++) for (int j1 = 0; j1 < n; j1++)
                for (int i2 = i1 + 1; i2 < n; i2++) for (int j2 = 0; j2 < n; j2++) {
                    if (j2 == j1 || until[i1][j1] > it || until[i2][j2] > it) continue;
                    double r = fabs(ratio2(w, i1, j1, i2, j2));
                    if (r > bp) bp = r, p[0] = i1, p[1] = j1, p[2] = i2, p[3] = j2;
                }
            if (bp > 0) {
                flip(w, p[0], p[1]); flip(w, p[2], p[3]);
                until[p[0]][p[1]] = until[p[2]][p[3]] = it + 40 + rnd(w) % 80;
                if (w->ld > w->bld + 1e-10) { refactor(w); if (w->ld > w->bld + 1e-10) keep(w); }
            }
        }
    }
}

static void *worker(void *arg) {
    W *w = arg;
    scramble(w, starts[w->id % nstart]);
    refactor(w);
    keep(w);
    int8_t elite[N][N];
    memcpy(elite, w->a, sizeof elite);
    for (int cyc = 0; time(NULL) < deadline; cyc++) {
        memcpy(w->a, elite, sizeof elite);
        if (cyc) {
            int k = kick_lo + rnd(w) % (kick_hi - kick_lo + 1);
            for (int t = 0; t < k; t++) w->a[rnd(w) % n][rnd(w) % n] *= -1;
        }
        if (refactor(w) == -INFINITY) continue;
        double cbest;
        if (tabu_mode) tabu_cycle(w, &cbest); else anneal_cycle(w, &cbest);
        report(w, cyc, cbest);
        memcpy(elite, w->best, sizeof elite);
    }
    return NULL;
}

static void load(const char *path, int8_t a[N][N]) {
    FILE *fp = fopen(path, "r");
    if (!fp) { perror(path); exit(1); }
    int8_t flat[N * N];
    int cnt = 0, v;
    while (cnt < N * N && fscanf(fp, "%d", &v) == 1) flat[cnt++] = v;
    fclose(fp);
    int sz = (int)lround(sqrt(cnt));
    if (sz * sz != cnt || (n && n != sz)) { fprintf(stderr, "%s: not a square matrix of the common size\n", path); exit(1); }
    n = sz;
    for (int k = 0; k < cnt; k++) a[k / n][k % n] = flat[k];
}

int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "hadamard seconds threads seed prefix save_above start...\n"); return 1; }
    int secs = atoi(argv[1]), th = atoi(argv[2]);
    uint64_t seed = strtoull(argv[3], 0, 10);
    prefix = argv[4];
    save_above = atof(argv[5]);
    for (int i = 6; i < argc && nstart < 16; i++) load(argv[i], starts[nstart++]);
    const char *e;
    if ((e = getenv("MODE"))) tabu_mode = !strcmp(e, "tabu");
    if ((e = getenv("T"))) sscanf(e, "%lf,%lf", &Thi, &Tlo);
    if ((e = getenv("CYCLE"))) cycle = atof(e);
    if ((e = getenv("PAIR"))) pair_p = atof(e);
    if ((e = getenv("KICK"))) sscanf(e, "%d,%d", &kick_lo, &kick_hi);
    deadline = time(NULL) + secs;
    for (int s = 0; s < nstart; s++) {
        W *w = calloc(1, sizeof(W));
        memcpy(w->a, starts[s], sizeof w->a);
        printf("start %d log10|det| = %.12f\n", s, refactor(w) / log(10.0));
        free(w);
    }
    printf("n=%d mode=%s T=%.4f..%.4f cycle=%.0f pair=%.2f kick=%d..%d\n", n, tabu_mode ? "tabu" : "sa", Thi, Tlo, cycle, pair_p, kick_lo, kick_hi);
    fflush(stdout);
    pthread_t tid[64];
    W *ws[64];
    for (int i = 0; i < th; i++) {
        ws[i] = calloc(1, sizeof(W));
        ws[i]->id = i;
        ws[i]->rng = seed * 0x9E3779B97F4A7C15ull + 0x51ED27ull * (i + 1) + 7;
        pthread_create(&tid[i], NULL, worker, ws[i]);
    }
    for (int i = 0; i < th; i++) pthread_join(tid[i], NULL);
    printf("done best %.10f\n", global_best / log(10.0));
    return 0;
}
