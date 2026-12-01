"""Open Problem Statement: Minimal Distortion Embeddings of Diversities in $\ell_1$

Proved in the note: distortion at most n for all diversities, O(log n) for Steiner diversities, O(k log n) for hypergraph Steiner diversities, and a ⌊n/2⌋ barrier for random phylogenetic approximation. Open: the true growth of f(n) for general diversities.

Following the Problem on p. 1: for a diversity (X, δ) with |X| = n, and the l1 diversity on R^k given by δ̂(A) = Σ_i max over a, b in A of |a_i − b_i|, find f(n) such that every such (X, δ) admits a map into an l1 diversity with distortion at most f(n). Success is a bound asymptotically smaller than n valid for all n-point diversities, improving Theorem 1 (p. 2), or a family of diversities whose required distortion rules out O(log n). Reproducing Theorem 2 for Steiner diversities does not count.

Take δ(A) = 1 for all |A| ≥ 2 on n points. Proposition 1 (p. 7) shows any random phylogenetic diversity dominating it has expected stretch at least ⌊n/2⌋, so the random-tree method behind Theorem 2 cannot give a sublinear bound in general. This obstructs one proof technique; it is not a lower bound on l1 distortion.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1712.01960'
PDF_SHA256 = '3e363f0b7d5c462530f73c9dbae47f5342d6670ef3873abcd670ba11c79bf2f0'
EVIDENCE = [(2, 'distortion has not been ruled out yet'), (7, 'the equivalent of a tree diversity) is much worse')]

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
