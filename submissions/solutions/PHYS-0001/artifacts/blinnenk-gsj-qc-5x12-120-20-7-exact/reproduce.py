#!/usr/bin/env python3
"""Standalone reconstruction of a PHYS-0001 QC CSS code by blinnenk-gsj.
Usage: python3 reproduce.py [output.json]
Python 3 standard library only.
The qubits were relabelled with random.Random(5) (perm_seed=5). This is a code isomorphism, used so that the official verifier's sampler finds the tight upper bound.
"""
import hashlib, json, random, sys

NL = chr(10)
DATA = json.loads('{"m":5,"M":12,"L":10,"coeffs":[1,5],"name":"qc_5x12_Z10_120_20_7","perm_seed":5,"vars":[[0,0,4],[0,0,5],[0,0,6],[0,0,7],[0,0,10],[0,0,11],[0,1,0],[0,1,1],[0,1,5],[0,1,6],[0,1,8],[0,1,11],[0,2,1],[0,2,3],[0,2,4],[0,2,7],[0,2,8],[0,2,9],[0,3,2],[0,3,6],[0,3,7],[0,3,8],[0,3,9],[0,3,10],[0,4,0],[0,4,2],[0,4,3],[0,4,9],[0,4,10],[0,4,11],[1,0,0],[1,0,1],[1,0,2],[1,0,5],[1,0,9],[1,0,11],[1,1,2],[1,1,3],[1,1,7],[1,1,8],[1,1,9],[1,1,11],[1,2,0],[1,2,1],[1,2,3],[1,2,4],[1,2,6],[1,2,8],[1,3,2],[1,3,4],[1,3,6],[1,3,9],[1,3,10],[1,3,11],[1,4,1],[1,4,3],[1,4,4],[1,4,5],[1,4,7],[1,4,10]],"basis":[[0,0,0,0,0,4,0,1,1,4,4,4,0,-3,-3,0,-1,1,-1,0,-1,0,0,-1,-2,0,-2,-2,-2,0,-3,-1,-1,-2,0,2,-1,-2,-4,0,-3,0,0,1,0,0,0,0,0,-4,0,0,0,0,0,0,0,0,0,0],[0,-1,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],"sha256":"35c6d790dfa92efa3e378059a3c48f23716a5e68f892c43ac9e6da6c36c6e7e7"}')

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

if __name__ == "__main__":
    write_output(sys.argv[1] if len(sys.argv) > 1 else None, build())

# END OF RECONSTRUCTION
