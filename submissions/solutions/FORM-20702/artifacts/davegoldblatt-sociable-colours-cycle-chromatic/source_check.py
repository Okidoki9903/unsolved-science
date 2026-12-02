"""Book of open problems : 11th workshop on graph classes, optimization, and width parameters (GROW 2024)

Reported in this book, not proved in it: the problem's authors state that, with James Davies and Liana Yepremyan (arXiv preprint 2410.05199, 2024), they disproved Babai's 1978 conjecture. The reported construction gives, for every g and k, a graph with girth ≥ g and chromatic number ≥ k with a proper edge-colouring in which no colour appears exactly once on any cycle (the case m = 1). Posed as open: the problem for every m ≥ 2.

Given positive integers m and k, decide whether there is a finite graph G with χ(G) ≥ k and a proper edge-colouring of G such that, on every cycle of G, each colour appears either zero times or more than m times (page 13 problem). Success means a construction for every pair (m,k), or a proof that χ is bounded in terms of m for some fixed m.

Any forest meets the cycle condition vacuously but has chromatic number at most 2, so it is rejected for k ≥ 3. A solution for m = 1 alone only reproduces the cited Davies–Hatzel–Yepremyan counterexample and does not answer the problem for general m.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://opus4.kobv.de/opus4-btu/files/7129/Open_problems_grow2024.pdf'
PDF_SHA256 = '5098f3a5fa9448d8cd13ea1ca4d8e4e1c5f80586061bf9bded1fcde61a3c0c0c'
EVIDENCE = [(13, 'each cycle contains no colour between one and m times'), (13, 'with girth at least g and chromatic number at least k')]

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
