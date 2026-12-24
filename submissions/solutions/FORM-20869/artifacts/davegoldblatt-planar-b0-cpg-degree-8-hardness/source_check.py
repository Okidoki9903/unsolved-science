"""Resolving Two Open Problems of Planar $B_k$-CPG Recognition: $k=0,1$

The authors prove NP-completeness for planar B0-CPG recognition at maximum degree at most 8 and for planar B1-CPG recognition at maximum degree at most 11. The abstract says these results settle two of the three planar recognition problems left open by Champseix, Galby, Munaro and Ries; the excerpt does not identify the third problem or state its current status, and it does not discuss whether the degree bounds are optimal.

Reproduce Theorem 3.1 (PDF p. 9): give a polynomial-time map from subcubic instances of HV-Rectilinear Planarity to planar graphs X(G) of maximum degree at most 8, such that G has an HV drawing if and only if X(G) is represented by pairwise interiorly disjoint axis-parallel grid segments whose touching pairs are exactly the edges. Success requires both directions of the equivalence (Lemma 3.3), linear output size with the degree count, and NP membership through the rank-compressed coordinate certificate of Lemma 2.1.

The diamond K4 minus an edge is planar with maximum degree 3, yet Lemma 3.1 shows it has no B0-CPG representation: each triangle forces a single common point, which would make the two non-adjacent vertices touch. A correct formulation rejects it because touching must coincide exactly with adjacency, so small degree and planarity alone never suffice.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2610.05838'
PDF_SHA256 = 'f80243a343a911214cf941f2816ea22a477f2af32c6e29d49de1e12ce36cba75'
EVIDENCE = [(9, 'maximum degree at most 8'), (4, 'the segments of a triangle have a unique')]

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
import unicodedata
from urllib.request import Request, urlopen


def normalized(text):
    return "".join(ch.lower() for ch in unicodedata.normalize("NFKC", text) if ch.isalnum())


def verify(path):
    actual = sha256(path.read_bytes()).hexdigest()
    if actual != PDF_SHA256:
        raise ValueError("The PDF differs from the edition cited in the submission.")
    result = subprocess.run(["pdftotext", "-layout", str(path), "-"], capture_output=True, check=True)
    pages = result.stdout.decode("utf-8").split("\f")
    for page, anchor in EVIDENCE:
        if not 1 <= page <= len(pages) or normalized(anchor) not in normalized(pages[page-1]):
            raise ValueError(f"Source passage missing from PDF page {page}")
    print("Verified the PDF fingerprint and both page-specific source passages.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Check the cited passages using Poppler pdftotext.")
    parser.add_argument("pdf", nargs="?", type=Path, help="local copy of the cited PDF")
    args = parser.parse_args()
    if args.pdf:
        verify(args.pdf)
    else:
        request = Request(PDF_URL, headers={"User-Agent": "Scientific catalog source check/1.0"})
        with urlopen(request, timeout=45) as response, tempfile.TemporaryDirectory() as tmp:
            local = Path(tmp) / "source.pdf"
            local.write_bytes(response.read())
            verify(local)
