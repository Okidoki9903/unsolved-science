// Caps in AG(8,3): sets of points of Z_3^8 with no three on a line (x + y + z = 0 with x, y, z distinct).
// The walk stays a cap. cnt[p] counts the pairs of the cap whose line runs through p; those pairs are disjoint, so
// forcing p in costs one point from each, a size change of 1 - cnt[p]. A move picks an outsider with cnt 1 to CMAX,
// forces it in when the change is accepted (Metropolis at temperature T, cooling from hi to lo over each cycle), makes
// the dropped points tabu for a while, then adds every free point that is not tabu. Each time the cap beats the best
// so far it is written to <out-prefix>-<size>.txt (from 440 up).
// cap <seconds> <seed> <out-prefix> <hi> <lo> <cycle-millions> [init-file [restart-millions]]
// With a restart interval the walk goes back to the init cap, minus 2 to 12 random points, every so many moves.
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define N 6561
#define CMAX 8
static int T81[81][81];
static int in[N], cnt[N], S[N], spos[N], ns;
static int bk[CMAX + 1][N], bn[CMAX + 1], bpos[N], bof[N];
static long tabu[N];
static uint64_t rng;
static inline uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static inline double unif(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }
static inline int third(int x, int y) { return T81[x / 81][y / 81] * 81 + T81[x % 81][y % 81]; }

static inline void rebucket(int q) {
    int b = !in[q] && cnt[q] <= CMAX ? cnt[q] : -1;
    if (b == bof[q]) return;
    if (bof[q] >= 0) { int o = bof[q], i = bpos[q], z = bk[o][--bn[o]]; bk[o][i] = z; bpos[z] = i; }
    if (b >= 0) { bpos[q] = bn[b]; bk[b][bn[b]++] = q; }
    bof[q] = b;
}
static void add(int p) {
    for (int i = 0; i < ns; i++) { int z = third(p, S[i]); cnt[z]++; rebucket(z); }
    in[p] = 1; spos[p] = ns; S[ns++] = p; rebucket(p);
}
static void del(int p) {
    in[p] = 0; int i = spos[p]; S[i] = S[--ns]; spos[S[i]] = i;
    for (int j = 0; j < ns; j++) { int z = third(p, S[j]); cnt[z]--; rebucket(z); }
    rebucket(p);
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }

static void fill(long it) {   // add free points that are not tabu, in random order
    for (;;) {
        int n0 = bn[0], start = n0 ? rnd() % n0 : 0, p = -1;
        for (int k = 0; k < n0; k++) { int q = bk[0][(start + k) % n0]; if (tabu[q] <= it) { p = q; break; } }
        if (p < 0) return;
        add(p);
    }
}

int main(int argc, char **argv) {
    double secs = atof(argv[1]); rng = 0x9E3779B97F4A7C15ull ^ (uint64_t)atoll(argv[2]) * 2654435761ull;
    const char *out = argv[3]; double hi = atof(argv[4]), lo = atof(argv[5]); double cyc = atof(argv[6]) * 1e6;
    for (int a = 0; a < 81; a++) for (int b = 0; b < 81; b++) {
        int r = 0, w = 1, x = a, y = b;
        for (int d = 0; d < 4; d++) { r += ((6 - x % 3 - y % 3) % 3) * w; x /= 3; y /= 3; w *= 3; }
        T81[a][b] = r;
    }
    for (int q = 0; q < N; q++) { bof[q] = -1; rebucket(q); }
    static int init[N], drop[N]; int ni = 0; long restart = argc > 8 ? (long)(atof(argv[8]) * 1e6) : 0;
    if (argc > 7) {
        FILE *f = fopen(argv[7], "r"); char line[64];
        while (fgets(line, sizeof line, f)) {
            int x = 0, d = 0;
            for (char *c = line; *c; c++) if (*c >= '0' && *c <= '2') { x = x * 3 + (*c - '0'); d++; }
            if (d == 8 && !in[x] && cnt[x] == 0) { add(x); init[ni++] = x; }
        }
        fclose(f);
        printf("start size=%d\n", ns); fflush(stdout);
    }
    fill(0);
    int best = ns; long it = 0; double t0 = now(), tlast = t0, T = hi;
    while (1) {
        it++;
        if (restart && it % restart == 0) {
            while (ns) del(S[ns - 1]);
            for (int i = 0; i < ni; i++) add(init[i]);
            for (int r = 2 + rnd() % 11; r > 0; r--) { int x = S[rnd() % ns]; del(x); tabu[x] = it + 50; }
        }
        double ph = fmod((double)it, cyc) / cyc; T = hi * pow(lo / hi, ph);
        int tot = 0; for (int c = 1; c <= CMAX; c++) tot += bn[c];
        if (!tot) { int x = S[rnd() % ns]; del(x); tabu[x] = it + 10; fill(it); continue; }
        int k = rnd() % tot, c = 1;
        while (k >= bn[c]) k -= bn[c++];
        int p = bk[c][k];
        if (tabu[p] > it) continue;
        int dsize = 1 - c;
        if (dsize < 0 && unif() >= exp(dsize / T)) continue;
        int nd = 0;
        for (int i = 0; i < ns; i++) { int y = third(p, S[i]); if (in[y] && y > S[i]) drop[nd++] = (rnd() & 1) ? S[i] : y; }
        for (int i = 0; i < nd; i++) { del(drop[i]); tabu[drop[i]] = it + 5 + rnd() % 20; }
        add(p);
        fill(it);
        if (ns > best) {
            best = ns;
            if (best >= 440) {
                char fn[512]; snprintf(fn, sizeof fn, "%s-%d.txt", out, best);
                FILE *f = fopen(fn, "w");
                for (int i = 0; i < ns; i++) { int x = S[i], w = 2187; for (int d = 0; d < 8; d++) { fprintf(f, "%d", (x / w) % 3); w /= 3; } fprintf(f, "\n"); }
                fclose(f);
            }
            printf("%.0fs it=%ld T=%.3f size=%d\n", now() - t0, it, T, best); fflush(stdout);
        }
        if ((it & 1023) == 0) {
            double t = now();
            if (t - tlast > 600) { printf("%.0fs it=%ld T=%.3f size=%d best=%d\n", t - t0, it, T, ns, best); fflush(stdout); tlast = t; }
            if (t - t0 > secs) break;
        }
    }
    printf("done best=%d now size=%d after %ld moves\n", best, ns, it);
    return 0;
}
