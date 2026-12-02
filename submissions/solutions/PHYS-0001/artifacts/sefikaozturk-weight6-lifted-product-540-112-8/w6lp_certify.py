#!/usr/bin/env python3
"""Rebuild and certify three weight-6 CSS codes for PHYS-0001: [[540,112,8]], [[1925,389,9]], [[2200,444,10]].

Construction: the five-block lifted product LP([1+u1, 1+u2], [1+v1, 1+v2]) over F2[G], with G metacyclic,
G = <a,b | a^m = b^k = 1, b a b^-1 = a^r>, element (i,j) = a^i b^j. Five blocks of |G| qubits:
  X-check (j,h): block (i,j) qubits g^-1 h for g in {e,u_i} (i = 1,2);  last block qubits h v for v in {e,v_j}
  Z-check (i,h): block (i,j) qubits h v^-1 for v in {e,v_j} (j = 1,2);  last block qubits g h for g in {e,u_i}
Every check has weight 6. X and Z checks commute because left and right multiplication commute.
4|G| checks on 5|G| qubits, so k >= |G| (rate >= 1/5).

usage:
  python3 w6lp_certify.py payload 540 out.json    # dense verifier payload (feed to verifiers/phys-0001-qldpc/verify.py)
  python3 w6lp_certify.py certify 2200            # exact distance (compiles the embedded C search with gcc)
Codes: 540, 1925, 2200. Only the 540 payload fits the repository's 5 MB file limit; the other two are rebuilt here.

The exact distance search (embedded C below) is exhaustive: every irreducible codeword whose minimum-index
qubit is q0 is found, because while the partial support S differs from the codeword c some check has odd
parity on S and even parity on c, so it contains a qubit of c \\ S; the search branches over that check's
qubits. A minimum-weight nontrivial logical is irreducible. For each found codeword, nontriviality is tested
against the reduced row-echelon basis of the other check matrix. It reports d_Z and d_X; "d=w+" means no
nontrivial logical of weight <= w exists.
"""
import sys, os, json, subprocess, tempfile
CODES = {  # m, k, r, (u1, u2), (v1, v2), claimed d
    '540':  (18, 6, 7,   [(1, 2), (8, 3)],  [(14, 1), (1, 1)], 8),
    '1925': (77, 5, 15,  [(53, 1), (10, 2)], [(25, 4), (24, 3)], 9),
    '2200': (44, 10, 25, [(1, 1), (43, 2)], [(1, 2), (27, 1)], 10),
}

import sys, itertools
def group(m, k, r):
    els = [(i, j) for j in range(k) for i in range(m)]; idx = {e: t for t, e in enumerate(els)}
    mul = lambda x, y: ((x[0] + pow(r, x[1], m) * y[0]) % m, (x[1] + y[1]) % k)
    inv = lambda x: ((-pow(r, (k - x[1]) % k, m) * x[0]) % m, (-x[1]) % k)
    assert pow(r, k, m) == 1 % m
    for x in els[:50]: assert mul(x, inv(x)) == (0, 0)
    return els, idx, mul, inv
def build(m, k, r, u, v):
    els, idx, mul, inv = group(m, k, r); N = len(els); e = (0, 0)
    A = [[e, u[0]], [e, u[1]]]; B = [[e, v[0]], [e, v[1]]]
    X, Z = [], []
    for j in range(2):
        for h in els:
            row = [(2 * i + j) * N + idx[mul(inv(g), h)] for i in range(2) for g in A[i]] + [4 * N + idx[mul(h, b)] for b in B[j]]
            X.append(row)
    for i in range(2):
        for h in els:
            row = [(2 * i + j) * N + idx[mul(h, inv(b))] for j in range(2) for b in B[j]] + [4 * N + idx[mul(g, h)] for g in A[i]]
            Z.append(row)
    return 5 * N, X, Z
def rank(rows):
    piv = {}; r = 0
    for row in rows:
        x = 0
        for q in row: x ^= 1 << q
        while x:
            hb = x.bit_length() - 1
            if hb in piv: x ^= piv[hb]
            else: piv[hb] = x; r += 1; break
    return r

DIST_C = r'''// Two-block group-algebra (2BGA) quantum codes: search + exact distance.
// H_X = [L(A) | R(B)], H_Z = [R(B)^T | L(A)^T] over GF(2)[G], G given by a multiplication table.
// Distance: exhaustive syndrome-guided cluster enumeration (iterative deepening). Every irreducible
// codeword containing its minimum-index qubit q0 is found: while the partial support S differs from
// the codeword c, some check has odd parity on S and even parity on c, so it contains a qubit of c \ S.
// The search branches over that check's qubits (index > q0), so it is exhaustive up to the weight bound.
//
// usage: bga table.bin N trials seed minrate wmax sizeA sizeB [fixedA fixedB...]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int N, NQ, W;              // group order, qubits = 2N, words per row
static int *T, *INV;
static int A[8], B[8], na, nb;
static u64 rng_s = 88172645463325252ULL;
static inline u64 rnd(void) { rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; return rng_s; }

// rows as qubit lists
static int *xq, *zq;              // xq[h*6 + i]: qubits of X-check h ; zq similarly (row length na+nb)
static int RL;
// qubit -> checks
static int *qx, *qz, QD;          // qx[q*QD + i]
static int *qxn, *qzn;

static u64 *rref_X, *rref_Z;      // fully reduced echelon bases
static int *piv_X, *piv_Z, rk_X, rk_Z;

static int build_rref(int *rows, u64 *out, int *piv) {
  // rows: N rows of RL qubit indices
  u64 *M = calloc((size_t)N * W, 8);
  for (int h = 0; h < N; h++) for (int i = 0; i < RL; i++) { int q = rows[h * RL + i]; if (q < 0) continue; M[(size_t)h * W + q / 64] ^= 1ULL << (q % 64); }
  int r = 0;
  for (int col = 0; col < NQ && r < N; col++) {
    int sel = -1;
    for (int i = r; i < N; i++) if (M[(size_t)i * W + col / 64] >> (col % 64) & 1) { sel = i; break; }
    if (sel < 0) continue;
    if (sel != r) for (int w = 0; w < W; w++) { u64 t = M[(size_t)sel * W + w]; M[(size_t)sel * W + w] = M[(size_t)r * W + w]; M[(size_t)r * W + w] = t; }
    for (int i = 0; i < N; i++) if (i != r && (M[(size_t)i * W + col / 64] >> (col % 64) & 1))
      for (int w = 0; w < W; w++) M[(size_t)i * W + w] ^= M[(size_t)r * W + w];
    piv[r] = col; r++;
  }
  memcpy(out, M, (size_t)r * W * 8);
  free(M);
  return r;
}

static int in_span(u64 *v, u64 *rref, int *piv, int rk) {
  static u64 tmp[128];
  memcpy(tmp, v, W * 8);
  for (int i = 0; i < rk; i++) { int p = piv[i]; if (tmp[p / 64] >> (p % 64) & 1) for (int w = 0; w < W; w++) tmp[w] ^= rref[(size_t)i * W + w]; }
  for (int w = 0; w < W; w++) if (tmp[w]) return 0;
  return 1;
}

// ---- cluster search ----
static int *chk_rows, *q2c, *q2cn;   // current check structure
static u64 *stab_rref; static int *stab_piv, stab_rk;
static int *par, *unsat, *upos, nunsat, *inS, q0, wlim, found, *Sq, Sn;
static long nodes; static int WIT[64], MAXQ = 3;

static inline void toggle(int q) {
  for (int i = 0; i < q2cn[q]; i++) {
    int c = q2c[q * QD + i];
    par[c] ^= 1;
    if (par[c]) { upos[c] = nunsat; unsat[nunsat++] = c; }
    else { int p = upos[c], last = unsat[--nunsat]; unsat[p] = last; upos[last] = p; }
  }
}
static void dfs(void) {
  nodes++;
  if (found) return;
  if (nunsat == 0) {
    static u64 v[128]; memset(v, 0, W * 8);
    for (int i = 0; i < Sn; i++) v[Sq[i] / 64] ^= 1ULL << (Sq[i] % 64);
    if (!in_span(v, stab_rref, stab_piv, stab_rk)) { found = Sn; for (int i = 0; i < Sn; i++) WIT[i] = Sq[i]; }
    return;
  }
  if (Sn >= wlim) return;
  if (nunsat > MAXQ * (wlim - Sn)) return;
  int c = unsat[nunsat - 1];
  for (int i = 0; i < RL; i++) {
    int q = chk_rows[c * RL + i];
    if (q <= q0 || inS[q]) continue;  /* q < 0 padding also skipped */
    inS[q] = 1; Sq[Sn++] = q; toggle(q);
    dfs();
    toggle(q); Sn--; inS[q] = 0;
    if (found) return;
  }
}
// returns exact min weight of nontrivial codeword up to wmax, or wmax+1 if none
static int min_logical(int *rows, int *qc, int *qcn, u64 *srref, int *spiv, int srk, int wmax, int *witness) {
  chk_rows = rows; q2c = qc; q2cn = qcn; stab_rref = srref; stab_piv = spiv; stab_rk = srk;
  for (int w = 1; w <= wmax; w++) {
    wlim = w; found = 0;
    for (q0 = 0; q0 < NQ && !found; q0++) {
      inS[q0] = 1; Sq[0] = q0; Sn = 1; toggle(q0);
      dfs();
      if (found && witness) { for (int i = 0; i < found; i++) witness[i] = WIT[i]; }
      toggle(q0); inS[q0] = 0; Sn = 0;
    }
    if (found) return w;
  }
  return wmax + 1;
}


int main(int argc, char **argv) {
  // usage: dist code.txt wmax   (code.txt: n mx mz rowlen, then mx rows of X-check qubits, then mz rows of Z-check qubits; rows padded with -1)
  FILE *f = fopen(argv[1], "r"); int wmax = atoi(argv[2]); int mx, mz;
  if (fscanf(f, "%d %d %d %d", &NQ, &mx, &mz, &RL) != 4) return 3;
  if (mx != mz) { fprintf(stderr, "needs mx == mz in this build\n"); }
  N = mx > mz ? mx : mz; W = (NQ + 63) / 64; QD = 8;
  xq = malloc((size_t)N * RL * sizeof(int)); zq = malloc((size_t)N * RL * sizeof(int));
  for (int i = 0; i < N * RL; i++) xq[i] = zq[i] = -1;
  for (int h = 0; h < mx; h++) for (int i = 0; i < RL; i++) if (fscanf(f, "%d", &xq[h * RL + i]) != 1) return 3;
  for (int h = 0; h < mz; h++) for (int i = 0; i < RL; i++) if (fscanf(f, "%d", &zq[h * RL + i]) != 1) return 3;
  fclose(f);
  qx = malloc((size_t)NQ * QD * sizeof(int)); qz = malloc((size_t)NQ * QD * sizeof(int)); qxn = calloc(NQ, sizeof(int)); qzn = calloc(NQ, sizeof(int));
  for (int h = 0; h < N; h++) for (int i = 0; i < RL; i++) { int q = xq[h * RL + i]; if (q >= 0) qx[q * QD + qxn[q]++] = h; q = zq[h * RL + i]; if (q >= 0) qz[q * QD + qzn[q]++] = h; }
  rref_X = malloc((size_t)N * W * 8); rref_Z = malloc((size_t)N * W * 8); piv_X = malloc(N * sizeof(int)); piv_Z = malloc(N * sizeof(int));
  par = calloc(N, sizeof(int)); unsat = malloc(N * sizeof(int)); upos = malloc(N * sizeof(int)); inS = calloc(NQ, sizeof(int)); Sq = malloc(64 * sizeof(int));
  MAXQ = 0; for (int q = 0; q < NQ; q++) { if (qxn[q] > MAXQ) MAXQ = qxn[q]; if (qzn[q] > MAXQ) MAXQ = qzn[q]; }
  rk_X = build_rref(xq, rref_X, piv_X); rk_Z = build_rref(zq, rref_Z, piv_Z);
  printf("n=%d k=%d rankX=%d rankZ=%d maxdeg=%d\n", NQ, NQ - rk_X - rk_Z, rk_X, rk_Z, MAXQ); fflush(stdout);
  int wit[64];
  int dZ = min_logical(xq, qx, qxn, rref_Z, piv_Z, rk_Z, wmax, wit);
  printf("dZ=%d%s\n", dZ, dZ > wmax ? "+ (no nontrivial codeword up to wmax)" : ""); fflush(stdout);
  int dX = min_logical(zq, qz, qzn, rref_X, piv_X, rk_X, wmax, wit);
  printf("dX=%d%s\n", dX, dX > wmax ? "+" : "");
  return 0;
}
'''

def certify(tag):
    m, k, r, u, v, d = CODES[tag]
    n, X, Z = build(m, k, r, u, v)
    assert all(len(set(row)) == 6 for row in X + Z)
    tmp = tempfile.mkdtemp(); c = os.path.join(tmp, 'dist.c'); exe = os.path.join(tmp, 'dist'); rows = os.path.join(tmp, 'rows.txt')
    open(c, 'w').write(DIST_C); subprocess.run(['gcc', '-O2', '-o', exe, c], check=True)
    with open(rows, 'w') as f:
        f.write(f"{n} {len(X)} {len(Z)} 6\n")
        for row in X + Z: f.write(' '.join(map(str, row)) + '\n')
    out = subprocess.run([exe, rows, str(d)], capture_output=True, text=True).stdout
    print(out.strip())
    ok = f"dZ={d}\n" in out and out.rstrip().endswith(f"dX={d}")
    print(f"[[{n},?,{d}]] over <a,b | a^{m}=b^{k}=1, bab^-1=a^{r}>:", 'CERTIFIED d =', d if ok else 'FAILED')
    return ok

def payload(tag, fn):
    m, k, r, u, v, d = CODES[tag]
    n, X, Z = build(m, k, r, u, v)
    HX = [[0] * n for _ in X]; HZ = [[0] * n for _ in Z]
    for R, row in zip(HX, X):
        for q in row: R[q] = 1
    for R, row in zip(HZ, Z):
        for q in row: R[q] = 1
    rx, rz = rank(X), rank(Z)
    f = lambda p: f"a^{p[0]} b^{p[1]}"
    name = (f"Weight-6 lifted product LP([1+u1, 1+u2], [1+v1, 1+v2]) over G = <a,b | a^{m} = b^{k} = 1, b a b^-1 = a^{r}> "
            f"(order {m*k}); u1 = {f(u[0])}, u2 = {f(u[1])}, v1 = {f(v[0])}, v2 = {f(v[1])}; [[{n},{n-rx-rz},{d}]]")
    json.dump({"name": name, "max_weight_limit": 6, "claimed_distance": d, "H_X": HX, "H_Z": HZ}, open(fn, 'w'))
    print('wrote', fn, f"[[{n},{n-rx-rz},{d}]]")

if __name__ == '__main__':
    if len(sys.argv) >= 3 and sys.argv[1] == 'certify': sys.exit(0 if certify(sys.argv[2]) else 1)
    elif len(sys.argv) >= 4 and sys.argv[1] == 'payload': payload(sys.argv[2], sys.argv[3])
    else: print(__doc__); sys.exit(2)
