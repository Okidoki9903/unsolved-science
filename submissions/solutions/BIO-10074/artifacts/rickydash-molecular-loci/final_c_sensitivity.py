#!/usr/bin/env python3
"""Exact quartet site-pattern sensitivity on the author's final C supermatrix."""

from pathlib import Path
import argparse, gzip, hashlib, io, json, re, tarfile
import numpy as np
from extract_focal import fasta, TAXA, EXPECTED_MD5, EXPECTED_SIZE, digest
from quartet_patterns import AA, GROUPS, T, E, O, P, count, SPLITS


def main():
    ap = argparse.ArgumentParser()
    root = Path(__file__).resolve().parent
    ap.add_argument(
        "--archive",
        type=Path,
        default=root / "Misof_et_al_Supplementary_Archives.tar.gz",
    )
    ap.add_argument(
        "--input", type=Path, help="Use the already extracted focal final C input"
    )
    ap.add_argument("--out", type=Path, default=root / "final_c_results")
    ap.add_argument("--labels", type=Path, default=root / "misof_pinned_nexson.json")
    a = ap.parse_args()
    a.out.mkdir(exist_ok=True, parents=True)
    if a.input:
        data = json.loads(gzip.decompress(a.input.read_bytes()))
        record = data["record"]
        source = data["source"]
    else:
        assert (
            a.archive.stat().st_size == EXPECTED_SIZE
            and digest(a.archive, "md5") == EXPECTED_MD5
        )
        with tarfile.open(a.archive, "r:gz") as outer:
            members = [
                m
                for m in outer.getmembers()
                if m.isfile() and re.search(r"Archive_8\.tar.gz$", m.name)
            ]
            assert len(members) == 1
            b = outer.extractfile(members[0]).read()
        sub = tarfile.open(fileobj=io.BytesIO(b), mode="r:*")
        files = [m for m in sub.getmembers() if m.isfile()]
        if len(files) == 1 and files[0].name.endswith(".tar.gz"):
            payload = sub.extractfile(files[0]).read()
            sub.close()
            sub = tarfile.open(fileobj=io.BytesIO(payload), mode="r:*")
            files = [m for m in sub.getmembers() if m.isfile()]
        print("ARCHIVE8_MEMBERS", [m.name for m in files], flush=True)
        selected = [
            m
            for m in files
            if re.search(r"/supermatrix_C\.(aa\.)?(fas|fasta)$", m.name, re.I)
        ]
        assert len(selected) == 1, selected
        raw = sub.extractfile(selected[0]).read()
        sub.close()
        seqs = fasta(raw.decode())
        assert len(set(len(s) for _, s in seqs)) == 1
        study = json.loads(a.labels.read_text())["nexml"]
        otus = next(iter(study["otusById"].values()))["otuById"]
        aliases = {
            o.get("^ot:ottTaxonName"): o["^ot:originalLabel"].strip()
            for o in otus.values()
        }
        focal = {}
        for header, s in seqs:
            name = re.sub("[^a-z0-9]+", " ", header.lower()).strip()
            hits = [
                t
                for t in TAXA
                if t.lower() in name
                or name == re.sub("[^a-z0-9]+", " ", aliases[t].lower()).strip()
            ]
            if hits:
                assert len(hits) == 1 and hits[0] not in focal
                focal[hits[0]] = s.upper()
        assert set(focal) == set(TAXA), (set(TAXA) - set(focal), [h for h, s in seqs])
        record = {
            "gene": "author_final_supermatrix_C",
            "alignment_length": len(seqs[0][1]),
            "sequences": focal,
        }
        source = {
            "original_file": selected[0].name,
            "original_file_sha256": hashlib.sha256(raw).hexdigest(),
            "original_sequence_records": len(seqs),
            "archive8_sha256": hashlib.sha256(b).hexdigest(),
            "original_outer_md5": EXPECTED_MD5,
            "outer_archive_fully_verified": True,
            "taxon_aliases": {t: aliases[t] for t in TAXA},
        }
        data = {"source": source, "record": record}
        with (a.out / "focal_final_C.json.gz").open("wb") as fh:
            with gzip.GzipFile(fileobj=fh, mode="wb", filename="", mtime=0) as z:
                z.write(
                    json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
                )
    lut = np.full(256, 255, dtype=np.uint8)
    for i, x in enumerate(AA):
        lut[ord(x)] = i
    recode = np.full(256, 255, dtype=np.uint8)
    for i, group in enumerate(GROUPS):
        for letter in group:
            recode[AA.index(letter)] = i
    arrays = {
        t: lut[np.frombuffer(s.encode(), dtype=np.uint8)]
        for t, s in record["sequences"].items()
    }
    rows = []
    for ei, e in enumerate(E):
        for oi, o in enumerate(O):
            for pi, p in enumerate(P):
                q = np.vstack([arrays[t] for t in [T, e, p, o]])
                for encoding, x in [("aa20", q), ("biochemical6", recode[q])]:
                    supports, n, base, constant = count(x)
                    rows.append(
                        {
                            "panel": f"E{ei + 1}_O{oi + 1}_P{pi + 1}",
                            "encoding": encoding,
                            "complete_sites": n,
                            "informative_site_support": dict(zip(SPLITS, supports)),
                            "complete_case_quartet_parsimony_scores": dict(
                                zip(SPLITS, [base - v for v in supports])
                            ),
                        }
                    )
    result = {
        "source": source,
        "alignment_length": record["alignment_length"],
        "rows": rows,
        "scope": "Author final representative supermatrix C; this is a column-filter sensitivity of the same data, not independent replication. No locus bootstrap is assigned to a single concatenated matrix, and no ML substitution model is fitted.",
        "script_sha256": digest(__file__),
    }
    (a.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(
        json.dumps(
            {
                "length": record["alignment_length"],
                "source": source,
                "rows": len(rows),
                "aa20_winners": [
                    max(
                        x["informative_site_support"],
                        key=x["informative_site_support"].get,
                    )
                    for x in rows
                    if x["encoding"] == "aa20"
                ],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
