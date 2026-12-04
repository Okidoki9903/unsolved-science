// Hensel lifting of a <4,4,4> scheme from GF(p) to Z/p^K.
//
// The Brent equations F(x) = sum_t a_t (x) b_t (x) c_t - T = 0 are solved mod p^(k+1) from a solution mod p^k by
// x += p^k d with J d = -F(x)/p^k (mod p), J the Jacobian of the scheme mod p. Free variables are set to 0, and
// variables that are 0 mod p are made free first, so zero coefficients stay zero where the system allows it.
//
// usage: lift scheme.txt [index] [K] > lifted.txt
// output: "p K r" then r lines of 48 residues in (-p^K/2, p^K/2], or "FAIL step k" if no lift exists.
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define D 16
#define NEQ (D * D * D)
#define MAXR 96

static int P, R, NV;
static uint8_t INV[16];
static uint8x16_t MULT[16];
typedef __int128 i128;

static int target(int x, int y, int z) {
  int i = x / 4, j = x % 4, j2 = y / 4, k = y % 4, k2 = z / 4, i2 = z % 4;
  return j == j2 && k == k2 && i == i2;
}

static int nextint(FILE *f, long *v) {
  int c;
  for (;;) {
    do c = fgetc(f); while (c == ' ' || c == '\n' || c == '\t' || c == '\r');
    if (c == EOF) return 0;
    if (c == '#') {
      do c = fgetc(f); while (c != '\n' && c != EOF);
      continue;
    }
    ungetc(c, f);
    return fscanf(f, "%ld", v) == 1;
  }
}

static inline long md(i128 v, long m) {
  long r = (long)(v % m);
  return r < 0 ? r + m : r;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: lift scheme.txt [index] [K]\n"); return 2; }
  int want = argc > 2 ? atoi(argv[2]) : 0, K = argc > 3 ? atoi(argv[3]) : 0;
  FILE *f = fopen(argv[1], "r");
  if (!f) { perror(argv[1]); return 2; }
  static long x[MAXR * 48];
  long p, r;
  for (int idx = 0;; idx++) {
    if (!nextint(f, &p) || !nextint(f, &r)) { fprintf(stderr, "no scheme %d\n", want); return 2; }
    if (r > MAXR) return 2;
    for (int i = 0; i < r * 48; i++) if (!nextint(f, &x[i])) { fprintf(stderr, "short scheme\n"); return 2; }
    if (idx == want) break;
  }
  fclose(f);
  P = p; R = r; NV = 48 * R;
  if (!K) { K = 1; for (i128 m = P; m * P < ((i128)1 << 61); m *= P) K++; }
  for (int a = 1; a < P; a++) for (int b = 1; b < P; b++) if (a * b % P == 1) INV[a] = b;
  for (int m = 0; m < 16; m++) {
    uint8_t tab[16];
    for (int v = 0; v < 16; v++) tab[v] = (m * v) % P;
    MULT[m] = vld1q_u8(tab);
  }
  for (int i = 0; i < NV; i++) x[i] = ((x[i] % P) + P) % P;

  // Column order: variables nonzero mod p first, so pivots land there and zero entries are free.
  int *col = malloc(NV * sizeof(int)), nc = 0;
  for (int i = 0; i < NV; i++) if (x[i]) col[nc++] = i;
  for (int i = 0; i < NV; i++) if (!x[i]) col[nc++] = i;
  int W = (NV + 1 + 15) & ~15;
  uint8_t *J = calloc((size_t)NEQ * W, 1), *M = malloc((size_t)NEQ * W);
  int *pos = malloc(NV * sizeof(int));
  for (int c = 0; c < NV; c++) pos[col[c]] = c;
  for (int t = 0; t < R; t++) {
    long *a = x + 48 * t, *b = a + 16, *c = a + 32;
    for (int i = 0; i < D; i++)
      for (int j = 0; j < D; j++)
        for (int k = 0; k < D; k++) {
          uint8_t *row = J + (size_t)((i * D + j) * D + k) * W;
          if (b[j] && c[k]) row[pos[48 * t + i]] = (row[pos[48 * t + i]] + b[j] * c[k]) % P;
          if (a[i] && c[k]) row[pos[48 * t + 16 + j]] = (row[pos[48 * t + 16 + j]] + a[i] * c[k]) % P;
          if (a[i] && b[j]) row[pos[48 * t + 32 + k]] = (row[pos[48 * t + 32 + k]] + a[i] * b[j]) % P;
        }
  }

  long pk = 1;
  int *pivrow = malloc(NV * sizeof(int));
  for (int k = 1; k < K; k++) {
    pk *= P;
    long m1 = pk * P;
    // F(x) mod p^(k+1); must vanish mod p^k.
    memcpy(M, J, (size_t)NEQ * W);
    for (int e = 0; e < NEQ; e++) {
      int i = e / (D * D), j = (e / D) % D, l = e % D;
      i128 s = -target(i, j, l);
      for (int t = 0; t < R; t++) {
        long a = x[48 * t + i], b = x[48 * t + 16 + j], c = x[48 * t + 32 + l];
        if (a && b && c) s = md(s + (i128)md((i128)a * b, m1) * c, m1);
      }
      long v = md(s, m1);
      if (v % pk) { fprintf(stderr, "internal: equation %d not 0 mod p^%d\n", e, k); return 1; }
      M[(size_t)e * W + NV] = (P - (v / pk) % P) % P;
    }
    // Gauss-Jordan elimination mod p on [J | rhs].
    int rank = 0;
    for (int c = 0; c < NV; c++) pivrow[c] = -1;
    uint8x16_t vp = vdupq_n_u8(P);
    for (int c = 0; c < NV && rank < NEQ; c++) {
      int pr = -1;
      for (int e = rank; e < NEQ; e++) if (M[(size_t)e * W + c]) { pr = e; break; }
      if (pr < 0) continue;
      uint8_t *a = M + (size_t)pr * W, *b = M + (size_t)rank * W;
      if (pr != rank)
        for (int q = 0; q < W; q += 16) {
          uint8x16_t u = vld1q_u8(a + q), v = vld1q_u8(b + q);
          vst1q_u8(a + q, v); vst1q_u8(b + q, u);
        }
      uint8x16_t sc = MULT[INV[b[c]]];
      for (int q = 0; q < W; q += 16) vst1q_u8(b + q, vqtbl1q_u8(sc, vld1q_u8(b + q)));
      for (int e = 0; e < NEQ; e++) {
        uint8_t *row = M + (size_t)e * W;
        if (e == rank || !row[c]) continue;
        uint8x16_t ml = MULT[(P - row[c]) % P];
        for (int q = 0; q < W; q += 16) {
          uint8x16_t s = vaddq_u8(vld1q_u8(row + q), vqtbl1q_u8(ml, vld1q_u8(b + q)));
          vst1q_u8(row + q, vminq_u8(s, vsubq_u8(s, vp)));
        }
      }
      pivrow[c] = rank++;
    }
    for (int e = rank; e < NEQ; e++)
      if (M[(size_t)e * W + NV]) { printf("FAIL step %d rank %d\n", k, rank); return 0; }
    for (int c = 0; c < NV; c++) {
      if (pivrow[c] < 0) continue;
      long d = M[(size_t)pivrow[c] * W + NV];
      int v = col[c];
      x[v] = md((i128)x[v] + (i128)d * pk, m1);
    }
    if (k == 1) fprintf(stderr, "jacobian rank %d of %d variables\n", rank, NV);
  }
  long mk = pk * P;
  printf("%d %d %d\n", P, K, R);
  for (int t = 0; t < R; t++) {
    for (int i = 0; i < 48; i++) {
      long v = x[48 * t + i] % mk;
      if (v > mk / 2) v -= mk;
      printf("%ld ", v);
    }
    putchar('\n');
  }
  return 0;
}
