"""Liens de similarité entre séquences et clusters (écart É2 de hypotheses.md).

Définition (texte du sceptique, É2) : pour chaque paire, 200 mélanges de la seconde séquence à
composition constante, graine fixée ; ajustement d'une loi de Gumbel aux 200 scores ;
p = probabilité de queue du score observé ; E = p × nombre de séquences de la base.
Lien si E < 1e-3. BLOSUM62, ouverture 11, extension 1.

Choix d'implémentation déclarés :
- Pénalités au sens BLAST (coût d'une brèche de longueur k = 11 + k) : biopython open = -12, extend = -1.
- Ajustement de Gumbel par la méthode des moments (beta = s·√6/π, mu = m − γ·beta).
- Graine de chaque paire = SHA-256 des deux identifiants triés (reproductible, indépendante de l'ordre).
- Lien « 12-mère exact partagé » calculé en plus ; cluster = composantes connexes de l'union.

Usage (WSL) :
  python code/simsearch.py --fasta a.fasta b.fasta ... --out results/sim/ [--negative-control] [--procs 30]
"""
import argparse
import hashlib
import json
import math
import random
import sys
import time
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path

N_SHUFFLES = 200
E_MAX = 1e-3
KMER = 12
EULER = 0.5772156649015329

_aligner = None


def get_aligner():
    global _aligner
    if _aligner is None:
        from Bio import Align
        from Bio.Align import substitution_matrices
        a = Align.PairwiseAligner()
        a.mode = "local"
        a.substitution_matrix = substitution_matrices.load("BLOSUM62")
        a.open_gap_score = -12
        a.extend_gap_score = -1
        _aligner = a
    return _aligner


def clean(seq):
    # BLOSUM62 de biopython connaît les 20 acides aminés + B Z X * ; on remplace le reste par X
    ok = set("ACDEFGHIKLMNPQRSTVWYBZX")
    return "".join(c if c in ok else "X" for c in seq.upper())


def read_fasta(path):
    out, name, buf = [], None, []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith(">"):
            if name:
                out.append((name, clean("".join(buf))))
            name, buf = line[1:].split()[0], []
        else:
            buf.append(line)
    if name:
        out.append((name, clean("".join(buf))))
    return out


def pair_seed(a, b):
    h = hashlib.sha256("|".join(sorted([a, b])).encode()).hexdigest()
    return int(h[:16], 16)


def evalue(args):
    (ida, sa), (idb, sb), n_db = args
    al = get_aligner()
    s = al.score(sa, sb)
    rng = random.Random(pair_seed(ida, idb))
    letters = list(sb)
    scores = []
    for _ in range(N_SHUFFLES):
        rng.shuffle(letters)
        scores.append(al.score(sa, "".join(letters)))
    m = sum(scores) / N_SHUFFLES
    var = sum((x - m) ** 2 for x in scores) / (N_SHUFFLES - 1)
    sd = math.sqrt(var) if var > 0 else 1e-9
    beta = sd * math.sqrt(6) / math.pi
    mu = m - EULER * beta
    z = (s - mu) / beta
    p = 1.0 - math.exp(-math.exp(-z)) if z < 700 else 0.0
    if p == 0.0 and z < 700:  # sous-dépassement : approximation de queue
        p = math.exp(-z)
    return ida, idb, s, p * n_db


def kmer_links(records, k=KMER):
    index = {}
    for rid, s in records:
        for i in range(len(s) - k + 1):
            index.setdefault(s[i:i + k], set()).add(rid)
    links = set()
    for ids in index.values():
        if len(ids) > 1:
            for a, b in combinations(sorted(ids), 2):
                links.add((a, b))
    return links


def components(ids, edges):
    parent = {i: i for i in ids}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for a, b in edges:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    groups = {}
    for i in ids:
        groups.setdefault(find(i), []).append(i)
    return sorted(groups.values(), key=lambda g: (-len(g), g[0]))


def shuffled_copy(records, seed=20261201):
    rng = random.Random(seed)
    out = []
    for rid, s in records:
        l = list(s)
        rng.shuffle(l)
        out.append(("SHUF|" + rid, "".join(l)))
    return out


def run_pairs(pairs, n_db, procs):
    t0 = time.time()
    with Pool(procs) as pool:
        res = pool.map(evalue, [(a, b, n_db) for a, b in pairs], chunksize=200)
    return res, time.time() - t0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fasta", nargs="+", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--procs", type=int, default=30)
    ap.add_argument("--negative-control", action="store_true",
                    help="toutes les séquences contre la base entièrement mélangée (arrêt si > 5 liens)")
    ap.add_argument("--limit", type=int, default=0, help="test : n'utiliser que les N premières séquences")
    args = ap.parse_args()

    records = []
    for f in args.fasta:
        records += read_fasta(f)
    seen = set()
    records = [(r, s) for r, s in records if not (r in seen or seen.add(r))]
    if args.limit:
        records = records[:args.limit]
    n_db = len(records)
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    meta = {"n_sequences": n_db, "n_shuffles": N_SHUFFLES, "e_max": E_MAX, "kmer": KMER,
            "gap_open_biopython": -12, "gap_extend_biopython": -1, "matrix": "BLOSUM62"}
    try:
        import Bio, numpy
        meta["biopython"] = Bio.__version__
        meta["numpy"] = numpy.__version__
    except Exception:
        pass

    if args.negative_control:
        shuf = shuffled_copy(records)
        pairs = [(a, b) for a in records for b in shuf if b[0][5:] != a[0]]
        res, dt = run_pairs(pairs, n_db, args.procs)
        links = [(a, b, s, e) for a, b, s, e in res if e < E_MAX]
        meta.update({"mode": "negative_control", "n_pairs": len(pairs), "n_links": len(links),
                     "seconds": round(dt, 1), "verdict": "ARRET (>5 liens)" if len(links) > 5 else "OK"})
        (out / "negative_control.json").write_text(json.dumps({"meta": meta, "links": links[:100]}, indent=1))
        print(json.dumps(meta, indent=1))
        sys.exit(2 if len(links) > 5 else 0)

    pairs = list(combinations(records, 2))
    res, dt = run_pairs(pairs, n_db, args.procs)
    sw_links = {(a, b) for a, b, s, e in res if e < E_MAX}
    km = kmer_links(records)
    norm = lambda a, b: tuple(sorted((a, b)))
    sw_links = {norm(a, b) for a, b in sw_links}
    km = {norm(a, b) for a, b in km}
    pos_found = len(km & sw_links)
    clusters = components([r for r, _ in records], sw_links | km)
    sizes = [len(c) for c in clusters]
    meta.update({"mode": "clusters", "n_pairs": len(pairs), "seconds": round(dt, 1),
                 "n_sw_links": len(sw_links), "n_kmer_links": len(km),
                 "positive_control_kmer_pairs_found_by_sw": f"{pos_found}/{len(km)}",
                 "n_clusters": len(clusters), "largest_cluster": max(sizes) if sizes else 0,
                 "size_distribution": {str(k): sizes.count(k) for k in sorted(set(sizes))}})
    with open(out / "pairs.tsv", "w") as f:
        f.write("id_a\tid_b\tscore\tE\n")
        for a, b, s, e in res:
            if e < 1.0:
                f.write(f"{a}\t{b}\t{s:.1f}\t{e:.3g}\n")
    (out / "clusters.json").write_text(json.dumps({"meta": meta, "clusters": clusters}, indent=1))
    print(json.dumps(meta, indent=1))


if __name__ == "__main__":
    main()
