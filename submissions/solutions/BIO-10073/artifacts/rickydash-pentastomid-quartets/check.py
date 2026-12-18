"""Recompute the observed quartets without collapsing characters into equality patterns."""

import argparse
import csv
import json
from pathlib import Path

import numpy as np

from quartets import FOCAL, ORDERS, matrix


def audit(cache, out):
    taxa = matrix(cache)
    alphabet = "ACDEFGHIKLMNPQRSTVWY"
    with (out/"quartets.csv").open(newline="") as stream:
        fits = list(csv.DictReader(stream))
    for fit in fits:
        names = [*FOCAL, fit["other"], fit["external_reference"]]
        indices = [[alphabet.find(letter) for letter in taxa[t]] for t in names]
        aligned = np.array(indices).T
        full = aligned[(aligned >= 0).all(axis=1)]
        assert len(full) == int(fit["complete_sites"])
        a,b,c,d = full[:, ORDERS[fit["tongue_worm_pairs_with"]]].T
        votes = (a == b) & (c == d) & (a != c)
        assert votes.sum() == int(fit["informative_split_sites"])
        es = json.loads(fit["retention_coefficients"])
        edges = [np.full((20,20),(1-e)/20) + e*np.eye(20) for e in es]
        # Every observed four-symbol column contributes its own actual amino-acid labels.
        left = edges[0][:,a]*edges[1][:,b]
        right = edges[2][:,c]*edges[3][:,d]
        values = np.einsum("ik,ij,jk->k", left, edges[4], right)/20
        np.testing.assert_allclose(np.log(values).sum(), float(fit["log_likelihood"]), rtol=1e-10, atol=1e-6)
    print(f"Matched raw informative-site counts and explicit site-by-site likelihoods for {len(fits)} fits.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    audit(args.cache,args.out)
