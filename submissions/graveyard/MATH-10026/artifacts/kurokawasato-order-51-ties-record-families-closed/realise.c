// Exact realisation of an orbit-structured Gram target in the bordered circulant family (b orbits of size m, f border
// rows), where rows of different orbits have constant inner product. Stage one lists, for each orbit, every b-tuple of
// first rows (each up to rotation) with the prescribed row sums whose periodic autocorrelations add up to g_k(s) - f;
// it is a meet-in-the-middle match on autocorrelation vectors. Stage two picks one tuple per orbit and the relative
// rotations so that every two orbits are orthogonal at all nonzero frequencies, which makes their cross-correlation
// constant; the frequency-0 part (row sums and border) comes from the input and is already consistent.
// realise <spec> <out> [max solutions]
// spec: "b m f", b rows of m ints (g_k), b rows of b ints (row sums L0), then u (b x f), v (f x b), F (f x f)
#include <complex.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MB 8
#define MM 32
#define MF 16
typedef double complex cx;

static int b, m, f, h;
static int g[MB][MM], L0[MB][MB], U[MB][MF], V[MF][MB], Fb[MF][MF];

typedef struct { uint32_t bits; int8_t paf[MM / 2 + 1]; } Seq;
typedef struct { int n; Seq *s; } SeqSet;
static SeqSet sets[2 * MM + 1];      // by row sum + m

static int rot_min(uint32_t x) {
    uint32_t y = x, mask = (1u << m) - 1;
    for (int r = 1; r < m; r++) {
        y = ((y << 1) | (y >> (m - 1))) & mask;
        if (y < x) return 0;
    }
    return 1;
}

static void build_set(int rs) {
    SeqSet *S = &sets[rs + m];
    if (S->s) return;
    int plus = (m + rs) / 2, cap = 1024;
    S->s = malloc(sizeof(Seq) * cap);
    for (uint32_t x = 0; x < (1u << m); x++) {
        if (__builtin_popcount(x) != plus || !rot_min(x)) continue;
        if (S->n == cap) S->s = realloc(S->s, sizeof(Seq) * (cap *= 2));
        Seq *q = &S->s[S->n++];
        q->bits = x;
        for (int s = 1; s <= h; s++) {
            int acc = 0;
            for (int t = 0; t < m; t++) acc += (((x >> t) & 1) ? 1 : -1) * (((x >> ((t + s) % m)) & 1) ? 1 : -1);
            q->paf[s] = acc;
        }
    }
}

// tuples per orbit: array of b sequence indices into sets[L0[k][l] + m]
typedef struct { int n, cap; int *idx; } Lib;
static Lib lib[MB];

static void lib_push(Lib *L, const int *id) {
    if (L->n == L->cap) L->idx = realloc(L->idx, sizeof(int) * b * (L->cap = L->cap ? 2 * L->cap : 1024));
    memcpy(L->idx + (size_t)L->n * b, id, sizeof(int) * b);
    L->n++;
}

// hash of the right half's PAF sums
typedef struct { uint64_t key; int start, count; } Bucket;
static uint64_t pafkey(const int *v) {
    uint64_t k = 1469598103934665603ull;
    for (int s = 1; s <= h; s++) { k ^= (uint64_t)(v[s] + 512); k *= 1099511628211ull; }
    return k;
}

static int hl, hr;   // split: left rows [0, hl), right rows [hl, b)
static int *rtup; static int rn, rcap; static uint64_t *rkey; static int (*rpaf)[MM / 2 + 1];

static void enum_right(int k, int l, int *id, int *acc) {
    if (l == b) {
        if (rn == rcap) {
            rcap = rcap ? 2 * rcap : 4096;
            rtup = realloc(rtup, sizeof(int) * hr * rcap);
            rkey = realloc(rkey, sizeof(uint64_t) * rcap);
            rpaf = realloc(rpaf, sizeof(*rpaf) * rcap);
        }
        memcpy(rtup + (size_t)rn * hr, id + hl, sizeof(int) * hr);
        memcpy(rpaf[rn], acc, sizeof(int) * (MM / 2 + 1));
        rkey[rn] = pafkey(acc);
        rn++;
        return;
    }
    SeqSet *S = &sets[L0[k][l] + m];
    for (int i = 0; i < S->n; i++) {
        int nacc[MM / 2 + 1];
        for (int s = 1; s <= h; s++) nacc[s] = acc[s] + S->s[i].paf[s];
        id[l] = i;
        enum_right(k, l + 1, id, nacc);
    }
}

static int cmpkey(const void *a, const void *b2) {
    uint64_t x = rkey[*(const int *)a], y = rkey[*(const int *)b2];
    return x < y ? -1 : x > y;
}

static int *order;
static void enum_left(int k, int l, int *id, int *acc, const int *need) {
    if (l == hl) {
        int want[MM / 2 + 1] = {0};
        for (int s = 1; s <= h; s++) want[s] = need[s] - acc[s];
        uint64_t key = pafkey(want);
        int lo = 0, hi = rn;
        while (lo < hi) { int mid = (lo + hi) / 2; if (rkey[order[mid]] < key) lo = mid + 1; else hi = mid; }
        for (int j = lo; j < rn && rkey[order[j]] == key; j++) {
            int r = order[j], ok = 1;
            for (int s = 1; s <= h; s++) ok &= rpaf[r][s] == want[s];
            if (!ok) continue;
            memcpy(id + hl, rtup + (size_t)r * hr, sizeof(int) * hr);
            lib_push(&lib[k], id);
        }
        return;
    }
    SeqSet *S = &sets[L0[k][l] + m];
    for (int i = 0; i < S->n; i++) {
        int nacc[MM / 2 + 1];
        for (int s = 1; s <= h; s++) nacc[s] = acc[s] + S->s[i].paf[s];
        id[l] = i;
        enum_left(k, l + 1, id, nacc, need);
    }
}

static void stage1(int k) {
    int need[MM / 2 + 1] = {0};
    for (int s = 1; s <= h; s++) need[s] = g[k][s] - f;
    for (int l = 0; l < b; l++) build_set(L0[k][l]);
    hl = b / 2; hr = b - hl;
    rn = 0;
    int id[MB], acc[MM / 2 + 1] = {0};
    enum_right(k, hl, id, acc);
    order = realloc(order, sizeof(int) * (rn ? rn : 1));
    for (int i = 0; i < rn; i++) order[i] = i;
    qsort(order, rn, sizeof(int), cmpkey);
    memset(acc, 0, sizeof acc);
    enum_left(k, 0, id, acc, need);
}

static cx W[MM][MM];   // W[w][t] = exp(-2 pi i w t / m)
static cx dft_of(uint32_t bits, int w) {
    cx s = 0;
    for (int t = 0; t < m; t++) s += (((bits >> t) & 1) ? 1.0 : -1.0) * W[w][t];
    return s;
}

// per orbit, per tuple: DFT of each sequence at w = 1..m-1
static cx *D[MB];
static int chosen_t[MB], chosen_r[MB][MB], nsol, maxsol = 1;
static const char *outpath;
static long long checks;

static void emit(void) {
    int n = b * m + f;
    FILE *fp = fopen(outpath, "w");
    if (!fp) { perror(outpath); exit(1); }
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            int val;
            if (i < b * m && j < b * m) {
                int k = i / m, p = i % m, l = j / m, q = j % m;
                uint32_t bits = sets[L0[k][l] + m].s[lib[k].idx[(size_t)chosen_t[k] * b + l]].bits;
                int t = ((q - p - chosen_r[k][l]) % m + 2 * m) % m;   // rotation by r: a'[t] = a[t - r]
                val = ((bits >> t) & 1) ? 1 : -1;
            } else if (i < b * m) val = U[i / m][j - b * m];
            else if (j < b * m) val = V[i - b * m][j / m];
            else val = Fb[i - b * m][j - b * m];
            fprintf(fp, "%s%d", j ? " " : "", val);
        }
        fputc('\n', fp);
    }
    fclose(fp);
    printf("solution %d written to %s\n", nsol + 1, outpath);
    fflush(stdout);
}

static void rec(int k) {
    if (nsol >= maxsol) return;
    if (k == b) { emit(); nsol++; return; }
    int nr = 1;
    for (int l = 1; l < b; l++) nr *= m;
    if (k == 0) nr = 1;
    for (int ti = 0; ti < lib[k].n && nsol < maxsol; ti++) {
        if (k == 0 && ti % 200 == 0) { printf("orbit-0 tuple %d / %d, checks %lld\n", ti, lib[0].n, checks); fflush(stdout); }
        cx *d = D[k] + (size_t)ti * b * m;
        // rotations only change phases: at every frequency the b terms of the inner product must close a polygon
        int closable = 1;
        for (int k2 = 0; k2 < k && closable; k2++) {
            cx *d2 = D[k2] + (size_t)chosen_t[k2] * b * m;
            for (int w = 1; w < m && closable; w++) {
                double mx = 0, sum = 0;
                for (int l = 0; l < b; l++) {
                    double a = cabs(d[l * m + w]) * cabs(d2[l * m + w]);
                    sum += a;
                    if (a > mx) mx = a;
                }
                if (mx > sum - mx + 1e-9) closable = 0;
            }
        }
        if (!closable) continue;
        for (int ri = 0; ri < nr && nsol < maxsol; ri++) {
            int r[MB] = {0}, x = ri;
            for (int l = 1; l < b; l++) { r[l] = k ? x % m : 0; x /= m; }
            int ok = 1;
            for (int k2 = 0; k2 < k && ok; k2++) {
                cx *d2 = D[k2] + (size_t)chosen_t[k2] * b * m;
                for (int w = 1; w < m && ok; w++) {
                    cx ip = 0;
                    for (int l = 0; l < b; l++)
                        ip += d[l * m + w] * W[w][r[l]] * conj(d2[l * m + w] * W[w][chosen_r[k2][l]]);
                    checks++;
                    if (cabs(ip) > 1e-6) ok = 0;
                }
            }
            if (!ok) continue;
            chosen_t[k] = ti;
            for (int l = 0; l < b; l++) chosen_r[k][l] = r[l];
            rec(k + 1);
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "realise spec out [max solutions]\n"); return 1; }
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { perror(argv[1]); return 1; }
    int ok = fscanf(fp, "%d %d %d", &b, &m, &f) == 3;
    if (!ok || b > MB || m > MM || m > 31 || f > MF) { fprintf(stderr, "bad sizes\n"); return 1; }
    for (int k = 0; k < b; k++) for (int s = 0; s < m; s++) ok &= fscanf(fp, "%d", &g[k][s]) == 1;
    for (int k = 0; k < b; k++) for (int l = 0; l < b; l++) ok &= fscanf(fp, "%d", &L0[k][l]) == 1;
    for (int k = 0; k < b; k++) for (int t = 0; t < f; t++) ok &= fscanf(fp, "%d", &U[k][t]) == 1;
    for (int t = 0; t < f; t++) for (int l = 0; l < b; l++) ok &= fscanf(fp, "%d", &V[t][l]) == 1;
    for (int t = 0; t < f; t++) for (int r = 0; r < f; r++) ok &= fscanf(fp, "%d", &Fb[t][r]) == 1;
    fclose(fp);
    if (!ok) { fprintf(stderr, "bad spec\n"); return 1; }
    outpath = argv[2];
    if (argc > 3) maxsol = atoi(argv[3]);
    h = m / 2;
    for (int w = 0; w < m; w++) for (int t = 0; t < m; t++) W[w][t] = cexp(-2 * M_PI * I * w * t / m);
    for (int k = 0; k < b; k++) {
        stage1(k);
        printf("orbit %d: %d tuples\n", k, lib[k].n);
        fflush(stdout);
        D[k] = malloc(sizeof(cx) * (size_t)(lib[k].n ? lib[k].n : 1) * b * m);
        for (int ti = 0; ti < lib[k].n; ti++)
            for (int l = 0; l < b; l++) {
                uint32_t bits = sets[L0[k][l] + m].s[lib[k].idx[(size_t)ti * b + l]].bits;
                for (int w = 0; w < m; w++) D[k][((size_t)ti * b + l) * m + w] = dft_of(bits, w);
            }
        if (!lib[k].n) { printf("no tuples for orbit %d: target not realisable in this family\n", k); return 0; }
    }
    rec(0);
    printf("done: %d solutions, %lld frequency checks\n", nsol, checks);
    return 0;
}
