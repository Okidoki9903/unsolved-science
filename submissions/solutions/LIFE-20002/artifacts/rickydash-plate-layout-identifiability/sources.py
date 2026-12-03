"""Read the author's quality-filtered UMI matrices and matching mixture/well metadata."""

import csv
import gzip
from pathlib import Path

import numpy as np

PROTOCOLS = ("celseq2", "sortseq")


def read(folder, protocol):
    count = Path(folder) / f"RNAmix_{protocol}.count.csv.gz"
    meta = Path(folder) / f"RNAmix_{protocol}.metadata.csv.gz"
    with gzip.open(meta, "rt") as f:
        r = csv.reader(f)
        headers = next(r)
        rows = [dict(zip(["id"] + headers, x, strict=True)) for x in r]
    by_name = {r["id"]: r for r in rows}
    with gzip.open(count, "rt") as f:
        iterator = csv.reader(f)
        wells = next(iterator)
        genes = []
        counts = []
        for name, *data in iterator:
            genes.append(name)
            counts.append(np.array(data, dtype=np.int32))
    assert set(wells) == set(by_name) and len(wells) == len(rows) == len(set(wells))
    assert len(genes) == len(set(genes))
    metadata = [by_name[k] for k in wells]
    mat = np.stack(counts).T
    return np.array(genes), mat, metadata
