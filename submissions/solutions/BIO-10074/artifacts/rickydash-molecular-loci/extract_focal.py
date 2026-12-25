#!/usr/bin/env python3
"""Extract unchanged focal masked-AA sequences from the original nested archive."""

from pathlib import Path
import argparse, gzip, hashlib, io, json, tarfile, re

EXPECTED_MD5 = "139509ae2703b4d78931760309c0cee7"
EXPECTED_SIZE = 793910423
TAXA = [
    "Tricholepidion gertschi",
    "Thermobia domestica",
    "Atelura formicaria",
    "Machilis hrabei",
    "Meinertellus cundinamarcensis",
    "Ephemera danica",
    "Epiophlebia superstes",
    "Periplaneta americana",
    "Tetrix subulata",
    "Drosophila melanogaster",
    "Apis mellifera",
    "Tribolium castaneum",
    "Bombyx mori",
]


def digest(p, kind="sha256"):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, kind).hexdigest()


def fasta(text):
    ans = []
    header = None
    parts = []
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith(">"):
            if header is not None:
                ans.append((header, "".join(parts)))
            header = line[1:]
            parts = []
        else:
            parts.append(line)
    if header is not None:
        ans.append((header, "".join(parts)))
    return ans


def main():
    ap = argparse.ArgumentParser()
    root = Path(__file__).resolve().parent
    ap.add_argument(
        "--archive",
        type=Path,
        default=root / "Misof_et_al_Supplementary_Archives.tar.gz",
    )
    ap.add_argument("--out", type=Path, default=root / "focal_alignments.json.gz")
    a = ap.parse_args()
    assert a.archive.stat().st_size == EXPECTED_SIZE
    assert digest(a.archive, "md5") == EXPECTED_MD5
    with tarfile.open(a.archive, "r:gz") as outer:
        members = outer.getmembers()
        names = [m.name for m in members if m.isfile()]
        print("OUTER", names, flush=True)
        chosen = [
            m
            for m in members
            if m.isfile() and re.search(r"Archive_7\.(tar|tar.gz)$", m.name)
        ]
        assert len(chosen) == 1, chosen
        b = outer.extractfile(chosen[0]).read()
        chosen_name = chosen[0].name
    full_verified = True
    with tarfile.open(fileobj=io.BytesIO(b), mode="r:*") as archive7:
        member = [
            m
            for m in archive7.getmembers()
            if m.isfile() and m.name.endswith("/aa_masked.tar.gz")
        ]
        assert len(member) == 1
        aa_bytes = archive7.extractfile(member[0]).read()
    nested = tarfile.open(fileobj=io.BytesIO(aa_bytes), mode="r:*")
    selected = [
        m
        for m in nested.getmembers()
        if m.isfile()
        and "aa_masked/" in m.name
        and not m.name.split("/")[-1].startswith("._")
    ]
    print(
        "MASKED_GENE_FILES",
        len(selected),
        [(m.name, m.size) for m in selected[:5]],
        flush=True,
    )
    assert len(selected) == 1478, len(selected)
    records = []
    sources = []
    headermap = {}
    for m in sorted(selected, key=lambda m: m.name):
        raw = nested.extractfile(m).read()
        allseq = fasta(raw.decode())
        assert len({len(s) for _, s in allseq}) == 1, m.name
        length = len(allseq[0][1])
        focal = {}
        for header, s in allseq:
            normalized = re.sub(r"[^a-z0-9]+", " ", header.lower())
            hits = [
                taxon
                for taxon in TAXA
                if re.sub(r"[^a-z0-9]+", " ", taxon.lower()) in normalized
            ]
            assert len(hits) <= 1, (m.name, header, hits)
            if hits:
                name = hits[0]
                assert name not in focal, (m.name, name)
                focal[name] = s.upper()
                headermap.setdefault(name, set()).add(header)
        records.append(
            {
                "gene": Path(m.name).name,
                "source_member": m.name,
                "alignment_length": length,
                "sequences": focal,
            }
        )
        sources.append(
            {
                "member": m.name,
                "bytes": len(raw),
                "sha256": hashlib.sha256(raw).hexdigest(),
                "n_original_records": len(allseq),
                "alignment_length": length,
                "focal_taxa_present": sorted(focal),
            }
        )
    for t in TAXA:
        assert t in headermap, ("taxon absent from entire archive", t)
    with a.out.open("wb") as fh:
        with gzip.GzipFile(fileobj=fh, mode="wb", filename="", mtime=0) as z:
            z.write(json.dumps(records, sort_keys=True, separators=(",", ":")).encode())
    meta = {
        "outer_archive": {
            "bytes": EXPECTED_SIZE,
            "md5": EXPECTED_MD5,
            "sha256": digest(a.archive) if full_verified else None,
            "full_archive_verified": full_verified,
        },
        "nested_member": chosen_name,
        "nested_member_sha256": hashlib.sha256(b).hexdigest(),
        "aa_subarchive_sha256": hashlib.sha256(aa_bytes).hexdigest(),
        "n_genes": len(records),
        "fixed_taxa": TAXA,
        "matched_headers": {k: sorted(v) for k, v in headermap.items()},
        "original_gene_files": sources,
        "focal_alignment_sha256": digest(a.out),
        "note": "Original masked columns and characters are preserved for focal sequences; no realignment or site trimming was performed in this extraction.",
    }
    (a.out.parent / "extraction_manifest.json").write_text(
        json.dumps(meta, indent=2) + "\n"
    )
    print(
        json.dumps(
            {
                "genes": len(records),
                "focal_file_bytes": a.out.stat().st_size,
                "focal_file_sha256": digest(a.out),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
