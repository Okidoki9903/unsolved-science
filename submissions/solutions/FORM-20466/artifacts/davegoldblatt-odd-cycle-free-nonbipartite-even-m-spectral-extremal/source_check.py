"""A survey of edge-spectral-Turán type problems in spectral graph theory: Results, conjectures and open problems

The survey reports proved cases (Theorem 2.9 for {C_3, C_5}, even m >= 150; Problem 3 for large even m). The statement for general k with threshold N(k) is given only as a conjecture.

Prove or refute Conjecture 2.11 (page 5): for each k >= 1 there is N(k) such that every non-bipartite graph G with even m >= N(k) edges and no cycle C_3, C_5, ..., C_{2k+1} has spectral radius at most that of S_{2k-1}(K_{3,(m-(2k-1))/3}), S^+_{2k-1}(K_{2,(m-(2k-1)-1)/2}) or S^-_{2k-1}(K_{3,(m-(2k-1)+1)/3}) when m-(2k-1) is 0, 1 or 2 mod 3 respectively. Equality must hold only for that graph. S^+ and S^- are built as on page 3; the base construction S_k(.) is the survey's notation, defined outside the excerpt. Success means all three residue classes with the uniqueness clause for every k, or one k with even m beyond any threshold violating a bound.

A proof for forbidden family {C_3, C_5} with even m >= 150 is rejected as new: it is the k = 2 instance, already Theorem 2.9 in the parts (a), (b) shown. An argument valid only for odd m is also rejected, because the conjecture is stated only for even m.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2512.19395'
PDF_SHA256 = '1828066f49ccdabe11a728bfc4894178e7c8dad833bde825198faff8746c2197'
EVIDENCE = [(5, 'By observing the extremal graphs in'), (4, 'solved Problem 4 for even')]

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
