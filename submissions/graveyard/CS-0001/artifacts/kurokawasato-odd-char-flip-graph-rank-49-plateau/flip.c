// Flip-graph random walk for the <4,4,4> matrix multiplication tensor over GF(p), p prime < 16 (n x n for n <= 4).
//
// A scheme is a list of rank-one terms a (x) b (x) c with a, b, c in GF(p)^16, cyclic convention:
// sum_t a_t[i*4+j] b_t[j*4+k] c_t[k*4+i] = 1 for every (i,j,k), every other coefficient 0.
// Moves (Kauers-Moosbauer): flips between two terms sharing a factor up to scale, reductions when two
// terms share two factors or a factor vanishes, and plus transitions (rank +1) when the walk stalls.
//
// usage: flip -p P [-d n] -i starts.txt -o outdir [-s seed] [-t target] [-x extra] [-l walklen]
//                 [-L plateau] [-B burnin] [-T seconds] [-S saverank] [-M maxsave] [-k stock] [-n (no look-ahead)]
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define MAXR 96
#define MAXSTART 4096

typedef uint8x16_t vec;

static int P, N = 4, D = 16;
static uint8_t INV[16];
static vec MUL[16];

static uint64_t rs[4];
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rnd64(void) {
  uint64_t r = rotl(rs[1] * 5, 7) * 9, t = rs[1] << 17;
  rs[2] ^= rs[0]; rs[3] ^= rs[1]; rs[1] ^= rs[2]; rs[0] ^= rs[3]; rs[2] ^= t; rs[3] = rotl(rs[3], 45);
  return r;
}
static inline uint32_t rnd(uint32_t n) { return (uint32_t)(((rnd64() >> 32) * n) >> 32); }

static inline vec vadd(vec x, vec y) {
  vec s = vaddq_u8(x, y);
  return vminq_u8(s, vsubq_u8(s, vdupq_n_u8(P)));
}
static inline vec vscale(vec x, int m) { return vqtbl1q_u8(MUL[m], x); }
static inline vec vaxpy(vec x, int m, vec y) { return vadd(x, vscale(y, m)); }
static inline int viszero(vec x) { return vmaxvq_u8(x) == 0; }

typedef struct {
  int r;
  vec f[MAXR][3];
  uint64_t key[MAXR][3];
  uint8_t sc[MAXR][3];
} scheme;

static uint64_t pack(vec v) {
  uint8_t b[16];
  vst1q_u8(b, v);
  uint64_t k = 0;
  for (int i = 0; i < 16; i++) k |= (uint64_t)b[i] << (4 * i);
  return k;
}

// key = packed vector scaled so its first nonzero entry is 1; sc = that entry.
static void normalize(vec v, uint64_t *key, uint8_t *sc) {
  uint8_t b[16];
  vst1q_u8(b, v);
  int i = 0;
  while (i < 16 && !b[i]) i++;
  if (i == 16) { *key = 0; *sc = 0; return; }
  *sc = b[i];
  *key = pack(vscale(v, INV[b[i]]));
}

static inline void refresh(scheme *S, int t, int m) { normalize(S->f[t][m], &S->key[t][m], &S->sc[t][m]); }

static void drop(scheme *S, int t) {
  int l = --S->r;
  if (t == l) return;
  memcpy(S->f[t], S->f[l], sizeof S->f[t]);
  memcpy(S->key[t], S->key[l], sizeof S->key[t]);
  memcpy(S->sc[t], S->sc[l], sizeof S->sc[t]);
}

static int verify(const scheme *S) {
  static uint8_t T[16][16][16];
  memset(T, 0, sizeof T);
  for (int t = 0; t < S->r; t++) {
    uint8_t a[16], b[16], c[16];
    vst1q_u8(a, S->f[t][0]); vst1q_u8(b, S->f[t][1]); vst1q_u8(c, S->f[t][2]);
    for (int x = 0; x < D; x++) if (a[x])
      for (int y = 0; y < D; y++) if (b[y]) {
        int ab = a[x] * b[y] % P;
        for (int z = 0; z < D; z++) if (c[z]) T[x][y][z] = (T[x][y][z] + ab * c[z]) % P;
      }
  }
  int bad = 0;
  for (int x = 0; x < D; x++)
    for (int y = 0; y < D; y++)
      for (int z = 0; z < D; z++) {
        int i = x / N, j = x % N, j2 = y / N, k = y % N, k2 = z / N, i2 = z % N;
        int want = (j == j2 && k == k2 && i == i2);
        bad += T[x][y][z] != want;
      }
  return bad;
}

static inline int lane(vec v, int i) {
  uint8_t b[16];
  vst1q_u8(b, v);
  return b[i];
}

// Kauers-Moosbauer reduction: the terms sharing t's factor in mode m (up to scale) whose factors in mode mx are
// linearly dependent can be rewritten with one term fewer. Applies it and returns 1 if possible.
static int group_reduce(scheme *S, int t, int m, int mx) {
  int g[16], ng = 0;
  uint64_t k = S->key[t][m];
  for (int u = 0; u < S->r && ng < 16; u++) if (S->key[u][m] == k) g[ng++] = u;
  if (ng < 2) return 0;
  vec bv[16], bc[16];
  int piv[16], nb = 0;
  for (int i = 0; i < ng; i++) {
    vec v = S->f[g[i]][mx];
    uint8_t e[16] = {0};
    e[i] = 1;
    vec c = vld1q_u8(e);
    for (int j = 0; j < nb; j++) {
      int x = lane(v, piv[j]);
      if (x) { v = vaxpy(v, P - x, bv[j]); c = vaxpy(c, P - x, bc[j]); }
    }
    if (!viszero(v)) {
      uint8_t b[16];
      vst1q_u8(b, v);
      int q = 0;
      while (!b[q]) q++;
      int inv = INV[b[q]];
      bv[nb] = vscale(v, inv); bc[nb] = vscale(c, inv); piv[nb++] = q;
      continue;
    }
    // sum_j c_j f[g_j][mx] = 0 with c_i = 1: f[g_i][mx] = sum_{j != i} -c_j f[g_j][mx].
    uint8_t cf[16];
    vst1q_u8(cf, c);
    int ti = g[i], my = 3 - m - mx;
    for (int j = 0; j < ng; j++) {
      if (j == i || !cf[j]) continue;
      int u = g[j];
      int alpha = S->sc[ti][m] * INV[S->sc[u][m]] % P;
      int beta = P - cf[j];
      S->f[u][my] = vaxpy(S->f[u][my], alpha * beta % P, S->f[ti][my]);
      refresh(S, u, my);
    }
    drop(S, ti);
    return 1;
  }
  return 0;
}

// Apply reductions and drop vanished terms until none is left.
static int reduce_all(scheme *S) {
  int changed = 0, again = 1;
  while (again) {
    again = 0;
    for (int t = 0; t < S->r && !again; t++) {
      if (!S->key[t][0] || !S->key[t][1] || !S->key[t][2]) { drop(S, t); again = changed = 1; break; }
      for (int m = 0; m < 3 && !again; m++)
        for (int d = 1; d < 3 && !again; d++)
          if (group_reduce(S, t, m, (m + d) % 3)) again = changed = 1;
    }
  }
  return changed;
}

// After a flip changed t's factor m1 and s's factor m2 (t, s share mode m): is a reduction now available?
static int local_reducible(scheme *S, int t, int s, int m, int m1, int m2) {
  if (!S->key[t][m1] || !S->key[s][m2]) return 1;
  return group_reduce(S, t, m, m1) || group_reduce(S, s, m, m2) || group_reduce(S, t, m2, m1) ||
         group_reduce(S, s, m1, m2) || group_reduce(S, t, m1, m) || group_reduce(S, t, m1, m2) ||
         group_reduce(S, s, m2, m) || group_reduce(S, s, m2, m1);
}

// Would t's factor m1, replaced by w, create a reduction with some term other than t?
static int creates_reduction(const scheme *S, int t, int m, int m1, int m2, vec w) {
  if (viszero(w)) return 1;
  uint64_t k; uint8_t sc;
  normalize(w, &k, &sc);
  for (int u = 0; u < S->r; u++) {
    if (u == t || S->key[u][m1] != k) continue;
    if (S->key[u][m] == S->key[t][m] || S->key[u][m2] == S->key[t][m2]) return 1;
  }
  return 0;
}

static long nflip, nplus, nreduce;

static int pick_pair(const scheme *S, int *pt, int *pm, int *ps) {
  int cand[MAXR];
  for (int tries = 0; tries < 32; tries++) {
    int t = rnd(S->r), m = rnd(3), nc = 0;
    uint64_t k = S->key[t][m];
    for (int u = 0; u < S->r; u++) if (u != t && S->key[u][m] == k) cand[nc++] = u;
    if (nc) { *pt = t; *pm = m; *ps = cand[rnd(nc)]; return 1; }
  }
  // Few flippable pairs left: count them all and draw one uniformly.
  int total = 0;
  for (int m = 0; m < 3; m++)
    for (int t = 0; t < S->r; t++)
      for (int u = t + 1; u < S->r; u++) total += S->key[u][m] == S->key[t][m];
  if (!total) return 0;
  int pick = rnd(total);
  for (int m = 0; m < 3; m++)
    for (int t = 0; t < S->r; t++)
      for (int u = t + 1; u < S->r; u++)
        if (S->key[u][m] == S->key[t][m] && pick-- == 0) {
          if (rnd(2)) { *pt = t; *ps = u; } else { *pt = u; *ps = t; }
          *pm = m;
          return 1;
        }
  return 0;
}

// One flip. Returns 0 if the scheme has no flippable pair.
static int flip(scheme *S, int lookahead, int reduce) {
  int t, m, s;
  if (!pick_pair(S, &t, &m, &s)) return 0;
  int m1 = (m + 1) % 3, m2 = (m + 2) % 3;
  if (rnd(2)) { int x = m1; m1 = m2; m2 = x; }
  int lam = S->sc[s][m] * INV[S->sc[t][m]] % P;
  int mu = 1 + rnd(P - 1);
  if (lookahead) {
    for (int c = 0; c < P - 1; c++) {
      int mc = (mu - 1 + c) % (P - 1) + 1;
      vec wt = vaxpy(S->f[t][m1], mc * lam % P, S->f[s][m1]);
      vec ws = vaxpy(S->f[s][m2], P - mc, S->f[t][m2]);
      if (creates_reduction(S, t, m, m1, m2, wt) || creates_reduction(S, s, m, m2, m1, ws)) { mu = mc; break; }
    }
  }
  S->f[t][m1] = vaxpy(S->f[t][m1], mu * lam % P, S->f[s][m1]);
  S->f[s][m2] = vaxpy(S->f[s][m2], P - mu, S->f[t][m2]);
  refresh(S, t, m1);
  refresh(S, s, m2);
  nflip++;
  int r0 = S->r;
  if (reduce ? local_reducible(S, t, s, m, m1, m2) : !S->key[t][m1] || !S->key[s][m2]) {
    reduce_all(S);
    if (S->r < r0) nreduce++;
  }
  return 1;
}

// a(x)b(x)c + a'(x)b'(x)c' = (a - v a')(x)b(x)c + a'(x)(v b - b')(x)c + a'(x)b'(x)(c + c'), modes permuted.
static void plus(scheme *S) {
  if (S->r + 1 > MAXR || S->r < 2) return;
  int t = rnd(S->r), s;
  do s = rnd(S->r); while (s == t);
  int x = rnd(3), y = (x + 1 + rnd(2)) % 3, z = 3 - x - y;
  int v = 1 + rnd(P - 1);
  int n = S->r++;
  vec a = S->f[t][x], b = S->f[t][y], c = S->f[t][z];
  vec a2 = S->f[s][x], b2 = S->f[s][y], c2 = S->f[s][z];
  S->f[t][x] = vaxpy(a, P - v, a2);
  S->f[n][x] = a2;
  S->f[n][y] = vaxpy(vscale(b, v), P - 1, b2);
  S->f[n][z] = c;
  S->f[s][z] = vadd(c, c2);
  for (int m = 0; m < 3; m++) { refresh(S, t, m); refresh(S, s, m); refresh(S, n, m); }
  nplus++;
  int g[3] = {t, s, n};
  for (int i = 0; i < 3; i++)
    for (int m = 0; m < 3; m++)
      if (group_reduce(S, g[i], m, (m + 1) % 3) || group_reduce(S, g[i], m, (m + 2) % 3)) { reduce_all(S); return; }
}

// Order-independent fingerprint of the set of terms (each term scaled to a canonical form).
static uint64_t fingerprint(const scheme *S) {
  uint64_t h = 0;
  for (int t = 0; t < S->r; t++) {
    uint64_t x = S->key[t][0] * 0x9E3779B97F4A7C15ull ^ S->key[t][1] * 0xC2B2AE3D27D4EB4Full ^
                 rotl(S->key[t][2] * 0x165667B19E3779F9ull, 29);
    x ^= x >> 31; x *= 0xBF58476D1CE4E5B9ull; x ^= x >> 29;
    h += x;
  }
  return h;
}

#define POOLMAX 4000
typedef struct { int n; scheme *s; uint64_t *fp; } pool;
static pool pools[MAXR + 1];

static int pool_add(int r, const scheme *S) {
  pool *q = &pools[r];
  uint64_t h = fingerprint(S);
  for (int i = 0; i < q->n; i++) if (q->fp[i] == h) return 0;
  if (!q->s) { q->s = malloc(POOLMAX * sizeof(scheme)); q->fp = malloc(POOLMAX * sizeof(uint64_t)); }
  int i = q->n < POOLMAX ? q->n++ : (int)rnd(POOLMAX);
  q->s[i] = *S;
  q->fp[i] = h;
  return 1;
}

static int nextint(FILE *f, int *v) {
  int c;
  for (;;) {
    do c = fgetc(f); while (c == ' ' || c == '\n' || c == '\t' || c == '\r');
    if (c == EOF) return 0;
    if (c == '#') {
      do c = fgetc(f); while (c != '\n' && c != EOF);
      continue;
    }
    ungetc(c, f);
    return fscanf(f, "%d", v) == 1;
  }
}

static int load(const char *path) {
  FILE *f = fopen(path, "r");
  if (!f) { perror(path); exit(2); }
  int p, r, n = 0;
  while (nextint(f, &p) && nextint(f, &r)) {
    if (p != P) { fprintf(stderr, "%s: scheme is mod %d, run is mod %d\n", path, p, P); exit(2); }
    if (r > MAXR) { fprintf(stderr, "%s: rank %d too large\n", path, r); exit(2); }
    scheme S;
    S.r = r;
    for (int t = 0; t < r; t++)
      for (int m = 0; m < 3; m++) {
        uint8_t b[16] = {0};
        for (int i = 0; i < D; i++) {
          int v;
          if (!nextint(f, &v)) { fprintf(stderr, "%s: short scheme\n", path); exit(2); }
          b[i] = ((v % P) + P) % P;
        }
        S.f[t][m] = vld1q_u8(b);
        refresh(&S, t, m);
      }
    int bad = verify(&S);
    if (bad) { fprintf(stderr, "%s: scheme %d fails mod %d (%d coefficients)\n", path, n, P, bad); exit(2); }
    reduce_all(&S);
    pool_add(S.r, &S);
    n++;
  }
  fclose(f);
  return n;
}

static void save(const scheme *S, const char *path, const char *tag) {
  FILE *f = fopen(path, "a");
  if (!f) { perror(path); return; }
  fprintf(f, "%d %d\n", P, S->r);
  for (int t = 0; t < S->r; t++) {
    for (int m = 0; m < 3; m++) {
      uint8_t b[16];
      vst1q_u8(b, S->f[t][m]);
      for (int i = 0; i < D; i++) fprintf(f, "%d ", b[i]);
    }
    fputc('\n', f);
  }
  fprintf(f, "# %s\n", tag);
  fclose(f);
}

static double now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

// Pool search (Kauers-Moosbauer Algorithm 2 with plus transitions): walks of at most `len` flips start from a
// random scheme of the lowest well-stocked rank; a walk that ends below its starting rank stocks the pool of the
// new rank, and one that returns to its starting rank through a different scheme stocks that pool.
int main(int argc, char **argv) {
  const char *in = NULL, *out = ".";
  uint64_t seed = 1;
  int target = 47, extra = 1, saverank = 48, lookahead = 1, stock = 50;
  long len = 20000000, plateau = 200000, maxsave = 2000, burnin = 0;
  double limit = 3600;
  int o;
  while ((o = getopt(argc, argv, "p:d:i:o:s:t:x:l:L:B:T:S:M:k:n")) != -1) {
    switch (o) {
      case 'p': P = atoi(optarg); break;
      case 'd': N = atoi(optarg); D = N * N; break;
      case 'i': in = optarg; break;
      case 'o': out = optarg; break;
      case 's': seed = strtoull(optarg, 0, 10); break;
      case 't': target = atoi(optarg); break;
      case 'x': extra = atoi(optarg); break;
      case 'l': len = atol(optarg); break;
      case 'L': plateau = atol(optarg); break;
      case 'B': burnin = atol(optarg); break;
      case 'T': limit = atof(optarg); break;
      case 'S': saverank = atoi(optarg); break;
      case 'M': maxsave = atol(optarg); break;
      case 'k': stock = atoi(optarg); break;
      case 'n': lookahead = 0; break;
      default: fprintf(stderr, "bad option\n"); return 2;
    }
  }
  if (P < 2 || P > 13 || N < 2 || N > 4 || !in) { fprintf(stderr, "need -p (prime < 16) and -i\n"); return 2; }
  for (int a = 1; a < P; a++) for (int b = 1; b < P; b++) if (a * b % P == 1) INV[a] = b;
  for (int m = 0; m < 16; m++) {
    uint8_t tab[16];
    for (int x = 0; x < 16; x++) tab[x] = (m * x) % P;
    MUL[m] = vld1q_u8(tab);
  }
  rs[0] = seed * 0x9E3779B97F4A7C15ull + 1; rs[1] = rs[0] ^ 0xD1B54A32D192ED03ull;
  rs[2] = rotl(rs[1], 17) + 7; rs[3] = rotl(rs[0], 31) ^ 0x94D049BB133111EBull;
  for (int i = 0; i < 16; i++) rnd64();
  int nin = load(in);

  char logp[512], savep[512], foundp[512];
  snprintf(logp, sizeof logp, "%s/log-%llu.txt", out, (unsigned long long)seed);
  snprintf(savep, sizeof savep, "%s/rank-le-%d-%llu.txt", out, saverank, (unsigned long long)seed);
  snprintf(foundp, sizeof foundp, "%s/FOUND-%llu.txt", out, (unsigned long long)seed);
  FILE *lg = fopen(logp, "a");
  if (!lg) { perror(logp); return 2; }
  setvbuf(lg, NULL, _IOLBF, 0);

  int best = MAXR;
  for (int r = 0; r <= MAXR; r++) if (pools[r].n && r < best) best = r;
  fprintf(lg, "start p=%d n=%d schemes=%d best=%d target=%d extra=%d len=%ld plateau=%ld stock=%d lookahead=%d burnin=%ld\n",
          P, N, nin, best, target, extra, len, plateau, stock, lookahead, burnin);
  long nwalk = 0, nsaved = 0, nfound = 0;
  double t0 = now(), tlast = t0;
  while (now() - t0 < limit) {
    int lvl = best;
    if (pools[lvl].n < stock) {
      int up = lvl + 1;
      while (up <= MAXR && !pools[up].n) up++;
      if (up <= MAXR && rnd(2)) lvl = up;
    }
    scheme S = pools[lvl].s[rnd(pools[lvl].n)];
    int r0 = S.r;
    uint64_t fp0 = fingerprint(&S);
    long since = 0, burn = 0;
    nwalk++;
    for (long i = 0; i < len; i++) {
      int r1 = S.r;
      int calm = burn > 0;
      int moved = flip(&S, lookahead && !calm, !calm);
      if (calm && --burn == 0) reduce_all(&S);
      if (!moved || (++since > plateau && S.r < r0 + extra)) {
        if (!moved && S.r >= r0 + extra) break;
        plus(&S);
        since = 0;
        burn = burnin;
      }
      if (S.r < r1) {
        since = 0;
        if (S.r <= r0 && fingerprint(&S) != fp0 && pool_add(S.r, &S) && S.r <= saverank && nsaved < maxsave) {
          char tag[96];
          snprintf(tag, sizeof tag, "seed %llu walk %ld flip %ld", (unsigned long long)seed, nwalk, nflip);
          save(&S, savep, tag);
          nsaved++;
        }
        if (S.r < best) {
          if (verify(&S)) { fprintf(lg, "BUG: invalid scheme\n"); return 1; }
          best = S.r;
          fprintf(lg, "%.0fs best %d (walk %ld, flips %ld)\n", now() - t0, best, nwalk, nflip);
        }
        if (S.r <= target && nfound < 100 && verify(&S) == 0) {
          save(&S, foundp, "target");
          nfound++;
          fprintf(lg, "%.0fs TARGET rank %d saved\n", now() - t0, S.r);
        }
        if (S.r < r0) break;
      }
      if ((i & 0xFFFF) == 0 && now() - tlast > 60) {
        tlast = now();
        fprintf(lg, "%.0fs flips %ld (%.2fM/s) walks %ld plus %ld red %ld best %d pools", tlast - t0, nflip,
                nflip / (tlast - t0) / 1e6, nwalk, nplus, nreduce, best);
        for (int r = best; r <= best + 4 && r <= MAXR; r++) fprintf(lg, " %d:%d", r, pools[r].n);
        fputc('\n', lg);
        if (verify(&S)) { fprintf(lg, "BUG: invalid scheme\n"); return 1; }
        if (now() - t0 > limit) break;
      }
    }
  }
  fprintf(lg, "end flips %ld walks %ld best %d pools", nflip, nwalk, best);
  for (int r = best; r <= best + 4 && r <= MAXR; r++) fprintf(lg, " %d:%d", r, pools[r].n);
  fputc('\n', lg);
  fclose(lg);
  return 0;
}
