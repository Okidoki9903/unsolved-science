"""Audit the taxon sampling and displayed relationships in two archived tree collections."""

import argparse
import csv
import hashlib
from io import StringIO
import json
from pathlib import Path
import re
from urllib.request import urlopen
from zipfile import ZipFile

from Bio import Phylo


SOURCES = {
    "oakley-opentree.json": ("https://raw.githubusercontent.com/OpenTreeOfLife/phylesystem-1/d20c5c6494a7c8664add10cb024e6cbf7d9c2ac9/study/ot_47/ot_1047/ot_1047.json",
                            "28e1325c16e2e0e64738dbc20aa7273b6b201a42f3047af017ec8d1571c212f3"),
    "bernot-trees.zip": ("https://zenodo.org/records/7331607/files/treefiles.zip",
                         "00b7cc3799804f9ec74fd89181eb64119a74cfed773c731b747aafa9adbb9ad6"),
}


def get(cache, filename):
    p = cache / filename
    url, digest = SOURCES[filename]
    if p.exists():
        contents = p.read_bytes()
    else:
        with urlopen(url, timeout=45) as response:
            contents = response.read()
    if hashlib.sha256(contents).hexdigest() != digest:
        raise ValueError(f"Unexpected contents for {filename}")
    if not p.exists():
        p.write_bytes(contents)
    return p


def curated_trees(path):
    root = json.loads(path.read_text())["nexml"]
    records = []
    for group in root["treesById"].values():
        otus = root["otusById"][group["@otus"]]["otuById"]
        for tree in group["treeById"].values():
            edges = [e for part in tree["edgeBySourceId"].values() for e in part.values()]
            parent = {e["@target"]: e["@source"] for e in edges}
            incoming = {e["@target"]: e for e in edges}
            children = {p: [e["@target"] for e in part.values()] for p,part in tree["edgeBySourceId"].items()}
            tips = {k: otus[n["@otu"]]["^ot:originalLabel"] for k,n in tree["nodeById"].items() if "@otu" in n}
            def descendants(n):
                if n in tips:
                    return {tips[n]}
                return set().union(*(descendants(k) for k in children[n]))
            assert descendants(tree["^ot:rootNodeId"]) == set(tips.values())
            focal, = [t for t,n in tips.items() if n.split()[0] == "Armillifer"]
            louse, = [t for t,n in tips.items() if n.split()[0] == "Argulus"]
            a = parent[focal]
            terminal_cluster = sorted(descendants(a))
            record = {"figure": tree["@label"], "terminals": len(tips), "tongue_worm":tips[focal],
                      "fish_louse":tips[louse], "sister_terminals": terminal_cluster,
                      "exclusive_pair": terminal_cluster == sorted([tips[focal], tips[louse]]),
                      "shared_parent": parent[focal] == parent[louse],
                      "next_larger_clade": sorted(descendants(parent[a])),
                      "bootstrap_as_archived": incoming[a].get("^ot:bootstrapValues")}
            assert record["exclusive_pair"] == record["shared_parent"]
            records.append(record)
    return records


def sampling(path):
    rows = []
    with ZipFile(path) as archive:
        for name in sorted(archive.namelist()):
            p = Path(name)
            if p.parent.as_posix() != "treefiles" or p.name.startswith(".") or not p.suffix:
                continue
            if p.suffix not in (".treefile", ".tre"):
                raise ValueError(f"Unexpected archive entry {p}")
            source = archive.read(name).decode("utf-8-sig")
            # Some files contain unquoted spaces in species names. Newick readers may retain only the epithet.
            label_pattern = r"(?<=[(,])([^(),:;]+)(?=[:,)])"
            clean_name = lambda token: "_".join(token.strip().strip("'").split())
            raw_names = [clean_name(m) for m in re.findall(label_pattern, source)]
            normalized = re.sub(label_pattern, lambda m: clean_name(m[1]), source)
            trees = list(Phylo.parse(StringIO(normalized), "newick"))
            parsed_names = []
            for i, t in enumerate(trees, 1):
                taxa = sorted(c.name for c in t.get_terminals())
                assert len(taxa) == len(set(taxa))
                parsed_names.extend(taxa)
                rows.append({"file": p.name, "tree_in_file": i, "terminals": len(taxa),
                             "Argulus": ",".join(v for v in taxa if v.startswith("Argulus_")),
                             "Armillifer": ",".join(v for v in taxa if v.startswith("Armillifer_")),
                             "all_taxon_labels": "|".join(taxa)})
            assert sorted(parsed_names) == sorted(raw_names)
    return rows


def main(cache, out):
    cache.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    oakley = curated_trees(get(cache, "oakley-opentree.json"))
    bernot = sampling(get(cache, "bernot-trees.zip"))
    with (out/"archived-tree-sampling.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=bernot[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(bernot)
    summary = {"Oakley_curated": oakley, "Bernot": {"files": len({r["file"] for r in bernot}),
        "trees": len(bernot), "with_Argulus": sum(bool(r["Argulus"]) for r in bernot),
        "with_Armillifer": sum(bool(r["Armillifer"]) for r in bernot),
        "min_max_terminals": [min(r["terminals"] for r in bernot),max(r["terminals"] for r in bernot)]}}
    (out/"tree-results.json").write_text(json.dumps(summary,indent=2,allow_nan=False)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    main(args.cache,args.out)
