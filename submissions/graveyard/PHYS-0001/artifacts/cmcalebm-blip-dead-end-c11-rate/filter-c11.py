#!/usr/bin/env python3
"""C11 |><|_3 C5 filter (PHYS-0001 M3 Path 2) — reuses filter-mersenne.py machinery.
G = C11 semidirect C5, r=3 (order 5 mod 11); |G|=55, n=110, bar k>=17.
d = ord_11(2) = 10, f = 2, one M_5(F_4) non-abelian block.
"""
import importlib.util
import random

spec = importlib.util.spec_from_file_location(
    "filter_mersenne", "/home/hatch/workspace/phys-0001-m3-path2/filter-mersenne.py")
fm = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fm)


def main():
    rng = random.Random(20261130)
    irr = fm.monic_irreds_upto(10)
    res = fm.run_family(11, 5, 3, 10, irr, rng)
    print("=" * 70)
    print("DISTANCE SIEVES (C11, exhaustive on max-k pairs)")
    G = res["G"]
    vecs = res["vecs"]
    reps_by_vec = {}
    for t, vec in vecs.items():
        reps_by_vec.setdefault(vec, t)
    done = set()
    dist = {}
    for vec, rep in reps_by_vec.items():
        for b in res["aligned_bs"](rep):
            if (rep, b) in done:
                continue
            done.add((rep, b))
            wx, wz = fm.sector_distances(G, rep, b)
            dist[(wx, wz)] = dist.get((wx, wz), 0) + 1
            kf = G.k_full(rep[0], rep[1], b[0], b[1])
            assert kf == res["maxk"]
    print("C11: max-k pairs sieved (one rep per nu-class): %d pairs, "
          "(d_X,d_Z) dist %s" % (len(done), dist))
    print("=" * 70)
    print("HEADLINE")
    print("C11: generating=%d; max nu=%d; max k=%d; rate=%.2f%%; 15%% reached: %s"
          % (len(res["gen"]), max(res["nu_hist"]), res["maxk"],
             100.0 * res["maxk"] / res["n"], res["maxk"] >= res["kmin"]))
    print("DONE")


if __name__ == "__main__":
    main()
