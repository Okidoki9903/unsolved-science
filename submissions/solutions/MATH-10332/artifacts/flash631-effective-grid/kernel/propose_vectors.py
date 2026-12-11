"""Optional numerical proposal; all accepted digits are verified separately."""

import json
import os
from math import ceil, floor
from pathlib import Path

for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np
from scipy.linalg import eigh, toeplitz
from flint import ctx
from verify_kernel import enclose


def propose(n):
    d = np.arange(1, 2*n, 2)
    w = np.zeros(2*n)
    w[d] = 1 / (np.pi * n * d * np.sin(np.pi*d/(4*n)))
    _, vec = eigh(toeplitz(w), subset_by_index=[2*n-1, 2*n-1])
    v = np.abs(vec[:, 0])
    h = np.rint((v[:n] + v[::-1][:n]) * 10**15).astype('int64').tolist()
    lo, hi = enclose(n, h)
    interval = [floor(float(lo)*10**12), ceil(float(hi)*10**12)]
    return dict(n=n, interval_1e12=interval, half_vector=h)


if __name__ == "__main__":
    ctx.prec = 128
    ctx.threads = 1
    rows = [propose(n) for n in (1, 2, 4, 8, 16, 34, 42, 63, 128, 256)]
    Path(__file__).with_name("kernel_vectors.json").write_text(json.dumps(rows)+"\n", encoding="utf-8")
