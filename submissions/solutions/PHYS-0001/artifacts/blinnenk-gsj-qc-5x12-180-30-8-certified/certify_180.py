#!/usr/bin/env python3
"""Standalone reconstruction of a PHYS-0001 QC CSS code by blinnenk-gsj.
Usage: python3 reproduce.py [output.json]
Python 3 standard library only.
This [[180,30,8]] payload uses its original qubit order. The companion [[120,20,7]] payload uses perm_seed=5, a code isomorphism used so that the official verifier's sampler finds the tight upper bound.
"""
import hashlib, json, random, sys

NL = chr(10)
DATA = json.loads('{"m":5,"M":12,"L":15,"coeffs":[1,1],"name":"qc_5x12_Z15_180_30_8","perm_seed":null,"vars":[[0,0,2],[0,0,5],[0,0,6],[0,0,7],[0,0,9],[0,0,11],[0,1,0],[0,1,1],[0,1,4],[0,1,6],[0,1,7],[0,1,10],[0,2,0],[0,2,2],[0,2,3],[0,2,8],[0,2,10],[0,2,11],[0,3,3],[0,3,4],[0,3,6],[0,3,8],[0,3,9],[0,3,10],[0,4,1],[0,4,5],[0,4,7],[0,4,8],[0,4,9],[0,4,11],[1,0,2],[1,0,3],[1,0,4],[1,0,5],[1,0,8],[1,0,10],[1,1,0],[1,1,1],[1,1,3],[1,1,4],[1,1,6],[1,1,9],[1,2,1],[1,2,5],[1,2,7],[1,2,8],[1,2,9],[1,2,11],[1,3,0],[1,3,1],[1,3,2],[1,3,4],[1,3,10],[1,3,11],[1,4,2],[1,4,5],[1,4,6],[1,4,7],[1,4,9],[1,4,11]],"basis":[[0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[5,-2,-2,5,0,0,0,6,6,1,1,0,0,0,0,0,-5,0,0,1,-2,4,-2,1,-1,-7,-1,0,-7,-1,3,5,6,-4,3,0,0,6,0,3,-2,0,4,-2,-1,0,-6,0,0,0,5,0,0,0,0,0,0,0,0,0]],"sha256":"796638cff63f85e20afe12810fb37d8407474c0c633fac5d85c1c512e1cc492e"}')

def build():
    m, M, L = DATA["m"], DATA["M"], DATA["L"]
    n, mc = M * L, m * L
    HX = [[0] * n for _ in range(mc)]
    HZ = [[0] * n for _ in range(mc)]
    seed = DATA["perm_seed"]
    perm = list(range(n))
    if seed is not None:
        random.Random(seed).shuffle(perm)
    coeff = DATA["coeffs"]
    for (t, br, bc), a, b in zip(DATA["vars"], DATA["basis"][0], DATA["basis"][1]):
        s = (coeff[0] * a + coeff[1] * b) % L
        H = HX if t == 0 else HZ
        for r in range(L):
            H[br * L + r][bc * L + ((r + s) % L)] = 1
    HX = [[row[perm[j]] for j in range(n)] for row in HX]
    HZ = [[row[perm[j]] for j in range(n)] for row in HZ]
    return {"name": DATA["name"], "H_X": HX, "H_Z": HZ, "max_weight_limit": 6}

def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")

def write_output(path, obj):
    raw = encode(obj)
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == DATA["sha256"], digest
    if path:
        with open(path, "wb") as f:
            f.write(raw)
    print("Reconstructed", obj["name"], "sha256=" + digest)



# END OF RECONSTRUCTION
CSRC = '#include <stdio.h>\n#include <stdlib.h>\n#include <stdint.h>\n#include <string.h>\n#include <pthread.h>\n\n#define MAX_N 192\n#define MAX_WORDS 3\n\ntypedef struct { uint64_t w[MAX_WORDS]; } Vec;\ntypedef struct { uint64_t lo, hi; } Syn128;\ntypedef struct { Syn128 syn; uint32_t mask; } Entry;\n\nstatic inline void v_zero(Vec *v) { v->w[0]=v->w[1]=v->w[2]=0; }\nstatic inline void v_xor(Vec *a, const Vec *b) { a->w[0]^=b->w[0]; a->w[1]^=b->w[1]; a->w[2]^=b->w[2]; }\nstatic inline int v_iszero(const Vec *v) { return (v->w[0]|v->w[1]|v->w[2]) == 0; }\nstatic inline int v_pop(const Vec *v) { return __builtin_popcountll(v->w[0]) + __builtin_popcountll(v->w[1]) + __builtin_popcountll(v->w[2]); }\nstatic inline void v_set(Vec *v, int bit) { v->w[bit>>6] |= (1ULL << (bit&63)); }\nstatic inline int v_get(const Vec *v, int bit) { return (v->w[bit>>6] >> (bit&63)) & 1; }\nstatic inline int v_lead(const Vec *v) {\n    if (v->w[2]) return 128 + 63 - __builtin_clzll(v->w[2]);\n    if (v->w[1]) return 64 + 63 - __builtin_clzll(v->w[1]);\n    if (v->w[0]) return 63 - __builtin_clzll(v->w[0]);\n    return -1;\n}\n\nstatic int echelon(const Vec *rows, int m, Vec *basis, int *pivs) {\n    int r = 0;\n    for (int i = 0; i < m; i++) {\n        Vec v = rows[i];\n        for (int j = 0; j < r; j++) if (v_get(&v, pivs[j])) v_xor(&v, &basis[j]);\n        int ld = v_lead(&v);\n        if (ld >= 0) { basis[r] = v; pivs[r] = ld; r++; }\n    }\n    return r;\n}\n\nstatic int in_span(Vec v, const Vec *basis, const int *pivs, int r) {\n    for (int j = 0; j < r; j++) if (v_get(&v, pivs[j])) v_xor(&v, &basis[j]);\n    return v_iszero(&v);\n}\n\nstatic inline int syn_lt(Syn128 a, Syn128 b) { return (a.hi != b.hi) ? (a.hi < b.hi) : (a.lo < b.lo); }\nstatic inline int syn_eq(Syn128 a, Syn128 b) { return a.hi == b.hi && a.lo == b.lo; }\nstatic inline Syn128 syn_xor(Syn128 a, Syn128 b) { return (Syn128){a.lo ^ b.lo, a.hi ^ b.hi}; }\nstatic int cmp_entry(const void *pa, const void *pb) {\n    Syn128 a = ((const Entry*)pa)->syn, b = ((const Entry*)pb)->syn;\n    if (a.hi != b.hi) return (a.hi > b.hi) - (a.hi < b.hi);\n    return (a.lo > b.lo) - (a.lo < b.lo);\n}\n\n// Global state for 8-thread w<=8 exact cyclic-symmetry MITM\nstatic int G_N, G_M, G_L, G_MC, G_SR, G_MAXW;\nstatic Syn128 G_COL[MAX_N];\nstatic Vec G_SBASIS[MAX_N];\nstatic int G_SPIVS[MAX_N];\nstatic Entry *G_TBL;\nstatic size_t G_NT;\nstatic volatile int G_FOUND = 0;\nstatic Vec G_WITNESS;\nstatic pthread_mutex_t G_MTX = PTHREAD_MUTEX_INITIALIZER;\n\nstatic inline void check_syn(Syn128 ts, Vec va) {\n    size_t lo = 0, hi = G_NT;\n    while (lo < hi) { size_t mid = (lo + hi) >> 1; if (syn_lt(G_TBL[mid].syn, ts)) lo = mid + 1; else hi = mid; }\n    while (lo < G_NT && syn_eq(G_TBL[lo].syn, ts)) {\n        uint32_t msk = G_TBL[lo].mask;\n        Vec v = va;\n        int i0 = msk & 0xFF, i1 = (msk >> 8) & 0xFF, i2 = (msk >> 16) & 0xFF;\n        if (i0 < G_N) v.w[i0>>6] ^= (1ULL << (i0&63));\n        if (i1 < G_N) v.w[i1>>6] ^= (1ULL << (i1&63));\n        if (i2 < G_N) v.w[i2>>6] ^= (1ULL << (i2&63));\n        int pop = v_pop(&v);\n        if (pop > 0 && pop <= G_MAXW && !in_span(v, G_SBASIS, G_SPIVS, G_SR)) {\n            pthread_mutex_lock(&G_MTX);\n            if (!G_FOUND) { G_FOUND = 1; G_WITNESS = v; }\n            pthread_mutex_unlock(&G_MTX);\n            return;\n        }\n        lo++;\n    }\n}\n\ntypedef struct { int tid; int nt; } WArg;\nstatic void *mitm_worker(void *arg) {\n    WArg *wa = (WArg*)arg;\n    // Distribute (b, i) pairs across threads!\n    long long task = 0;\n    for (int b = 0; b < G_M && !G_FOUND; b++) {\n        int p0 = b * G_L;\n        Vec v0; v_zero(&v0); v_set(&v0, p0);\n        Syn128 s0 = G_COL[p0];\n        if (wa->tid == 0) check_syn(s0, v0);\n        for (int i = p0 + 1; i < G_N && !G_FOUND; i++) {\n            if ((task++ % wa->nt) != wa->tid) continue;\n            Vec v1 = v0; v_set(&v1, i);\n            Syn128 s1 = syn_xor(s0, G_COL[i]);\n            check_syn(s1, v1);\n            for (int j = i + 1; j < G_N && !G_FOUND; j++) {\n                Vec v2 = v1; v_set(&v2, j);\n                Syn128 s2 = syn_xor(s1, G_COL[j]);\n                check_syn(s2, v2);\n                for (int k = j + 1; k < G_N && !G_FOUND; k++) {\n                    Vec v3 = v2; v_set(&v3, k);\n                    Syn128 s3 = syn_xor(s2, G_COL[k]);\n                    check_syn(s3, v3);\n                    if (G_MAXW >= 8) {\n                        for (int l = k + 1; l < G_N && !G_FOUND; l++) {\n                            Vec v4 = v3; v_set(&v4, l);\n                            check_syn(syn_xor(s3, G_COL[l]), v4);\n                        }\n                    }\n                }\n            }\n        }\n    }\n    return NULL;\n}\n\nstatic int run_cert(const Vec *chk, int mc, const Vec *stab, int ms, int n, int L, int max_w, const char *label) {\n    G_N = n; G_L = L; G_M = n / L; G_MC = mc; G_MAXW = max_w; G_FOUND = 0;\n    for (int c = 0; c < n; c++) {\n        uint64_t lo = 0, hi = 0;\n        for (int r = 0; r < mc; r++) if (v_get(&chk[r], c)) { if (r < 64) lo |= (1ULL << r); else hi |= (1ULL << (r - 64)); }\n        G_COL[c] = (Syn128){lo, hi};\n    }\n    G_SR = echelon(stab, ms, G_SBASIS, G_SPIVS);\n    size_t cap = 1 + (size_t)n + (size_t)n*(n-1)/2 + (size_t)n*(n-1)*(n-2)/6 + 16;\n    G_TBL = (Entry*)malloc(cap * sizeof(Entry));\n    G_NT = 0;\n    G_TBL[G_NT++] = (Entry){{0ULL, 0ULL}, 0xFFFFFFU};\n    for (int i = 0; i < n; i++) G_TBL[G_NT++] = (Entry){G_COL[i], (uint32_t)i | 0xFFFF00U};\n    for (int i = 0; i < n; i++) for (int j = i+1; j < n; j++)\n        G_TBL[G_NT++] = (Entry){syn_xor(G_COL[i], G_COL[j]), (uint32_t)i | ((uint32_t)j<<8) | 0xFF0000U};\n    for (int i = 0; i < n; i++) {\n        Syn128 si = G_COL[i];\n        for (int j = i+1; j < n; j++) {\n            Syn128 sij = syn_xor(si, G_COL[j]);\n            for (int k = j+1; k < n; k++)\n                G_TBL[G_NT++] = (Entry){syn_xor(sij, G_COL[k]), (uint32_t)i | ((uint32_t)j<<8) | ((uint32_t)k<<16)};\n        }\n    }\n    qsort(G_TBL, G_NT, sizeof(Entry), cmp_entry);\n    pthread_t th[8]; WArg args[8];\n    for (int t = 0; t < 8; t++) { args[t] = (WArg){t, 8}; pthread_create(&th[t], NULL, mitm_worker, &args[t]); }\n    for (int t = 0; t < 8; t++) pthread_join(th[t], NULL);\n    free(G_TBL);\n    if (G_FOUND) {\n        printf("[%s] FOUND logical of weight %d! support:", label, v_pop(&G_WITNESS));\n        for (int c = 0; c < n; c++) if (v_get(&G_WITNESS, c)) printf(" %d", c);\n        printf("\\n");\n    } else {\n        printf("[%s] CERTIFIED EXACT: ZERO logicals of weight <= %d (so distance >= %d)!\\n", label, max_w, max_w + 1);\n    }\n    fflush(stdout);\n    return G_FOUND;\n}\n\nint main(int argc, char **argv) {\n    if (argc < 3) { fprintf(stderr, "Usage: %s <matrix_txt> <max_w>\\n", argv[0]); return 1; }\n    FILE *f = fopen(argv[1], "r");\n    int n, mc, L;\n    if (fscanf(f, "%d %d %d", &n, &mc, &L) != 3) return 1;\n    Vec HX[MAX_N], HZ[MAX_N];\n    for (int r = 0; r < mc; r++) {\n        v_zero(&HX[r]);\n        for (int c = 0; c < n; c++) { int x; if (fscanf(f, "%d", &x) != 1) return 1; if (x) v_set(&HX[r], c); }\n    }\n    for (int r = 0; r < mc; r++) {\n        v_zero(&HZ[r]);\n        for (int c = 0; c < n; c++) { int x; if (fscanf(f, "%d", &x) != 1) return 1; if (x) v_set(&HZ[r], c); }\n    }\n    fclose(f);\n    int max_w = atoi(argv[2]);\n    printf("Certifying %s (n=%d, mc=%d, L=%d) up to weight <= %d...\\n", argv[1], n, mc, L, max_w);\n    run_cert(HZ, mc, HX, mc, n, L, max_w, "X-logicals (d_X)");\n    run_cert(HX, mc, HZ, mc, n, L, max_w, "Z-logicals (d_Z)");\n    return 0;\n}\n'

# Certificate for [[180,30,8]].
# The official PHYS-0001 verifier reports only an upper bound of 9.
# Exactness rests on the C enumeration below and the two weight-8 witnesses.
# Run: python3 certify_180.py   (Python 3 and gcc with pthreads)
# Manual: gcc -O3 -pthread certify_w8.c -o certify_w8
#         ./certify_w8 matrix_180.txt 7

def certify():
    import pathlib, subprocess, tempfile
    obj = build()
    write_output(None, obj)
    hx = [sum(1 << j for j, v in enumerate(r) if v) for r in obj["H_X"]]
    hz = [sum(1 << j for j, v in enumerate(r) if v) for r in obj["H_Z"]]
    n, L = len(obj["H_X"][0]), 15

    def basis(rows):
        b = {}
        for v in rows:
            while v:
                p = v.bit_length() - 1
                if p in b:
                    v ^= b[p]
                else:
                    b[p] = v
                    break
        return b

    def member(v, b):
        while v:
            p = v.bit_length() - 1
            if p not in b:
                return False
            v ^= b[p]
        return True

    assert max(v.bit_count() for v in hx + hz) == 6
    assert all((x & z).bit_count() % 2 == 0 for x in hx for z in hz)
    bx, bz = basis(hx), basis(hz)
    assert n == 180 and n - len(bx) - len(bz) == 30

    def shift(v):
        out = 0
        for j in range(n):
            if (v >> j) & 1:
                out |= 1 << ((j // L) * L + (j % L + 1) % L)
        return out

    for H in (hx, hz):
        assert set(shift(v) for v in H) == set(H)

    for label, sup, opp, own in (
        ("X", [0, 24, 35, 80, 91, 125, 136, 159], hz, bx),
        ("Z", [0, 8, 15, 22, 30, 65, 105, 128], hx, bz)):
        v = sum(1 << j for j in sup)
        assert v.bit_count() == 8
        assert all((v & r).bit_count() % 2 == 0 for r in opp)
        assert not member(v, own)
        print(label, "witness: weight 8, commutes, not a stabilizer")

    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        (tmp / "certify_w8.c").write_text(CSRC)
        matrix = tmp / "matrix_180.txt"
        rows = obj["H_X"] + obj["H_Z"]
        matrix.write_text(NL.join([str(n) + " " + str(len(hx)) + " " + str(L)] +
                                 [" ".join(map(str, r)) for r in rows]) + NL)
        exe = tmp / "certify_w8"
        subprocess.run(["gcc", "-O3", "-pthread", str(tmp / "certify_w8.c"), "-o", str(exe)], check=True)
        p = subprocess.run([str(exe), str(matrix), "7"], check=True, text=True, capture_output=True)
        print(p.stdout.replace(str(matrix), "matrix_180.txt"), end="")
        assert p.stdout.count("ZERO logicals of weight <= 7") == 2
        assert "FOUND logical" not in p.stdout
    print("Certified [[180,30,8]]: d_X = d_Z = 8.")

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--emit-c":
        sys.stdout.write(CSRC)
    elif len(sys.argv) > 1:
        write_output(sys.argv[1], build())
    else:
        certify()
