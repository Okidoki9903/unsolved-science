"""Candidate family generalizing the exhaustive-search extremizers (D = 3, 4):
A1: e_k -> e_{k-1} (k = 4..D-1), e_3 -> e_0, e_0 -> e_1 + e_2, e_2 -> e_1, e_1 -> 0 ;  A2 = |e_{D-1}><e_1|.
Prints i(A) mod p (fast) and exactly over Q (small D)."""
import sys
import numpy as np
import injidx_modp as M, injidx as X

def family(D):
    A1 = np.zeros((D, D), dtype=np.int64)
    A1[1, 0] = A1[2, 0] = 1          # e0 -> e1 + e2
    A1[1, 2] = 1                     # e2 -> e1
    if D >= 4:
        A1[0, 3] = 1                 # e3 -> e0
    for k in range(4, D):
        A1[k - 1, k] = 1             # ek -> e_{k-1}
    A2 = np.zeros((D, D), dtype=np.int64); A2[D - 1, 1] = 1   # e1 -> e_{D-1}
    return A1, A2

if __name__ == "__main__":
  for D in range(3, int(sys.argv[1]) + 1):
      A1, A2 = family(D)
      nmax = 3 * D * D
      r = M.index_mod([A1, A2], D, M.P1, nmax)
      ex = X.index_exact([A1.tolist(), A2.tolist()], D, nmax)[0] if D <= 7 else "skip"
      print(f"D={D}: i(A) mod p = {r}, exact Q = {ex};  D^2-D = {D*D-D}, D^2-D+1 = {D*D-D+1}", flush=True)
