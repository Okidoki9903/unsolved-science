"""Regularity of Einstein manifolds and the codimension 4 conjecture

Proved: singular set of codimension at least 4 (Theorem 1.4), and finitely many diffeomorphism types in dimension 4 (Theorem 1.12), which already bounds b_2 when n = 4. Posed without answer: the b_2 bound in general dimension n.

Decide Question 9.3 (packet page 62): is there a constant C = C(n, v, D) such that every Riemannian manifold M of dimension n with |Ric| ≤ n − 1, diam(M) ≤ D and Vol(B_1(p)) > v > 0 satisfies b_2(M) ≤ C? Success is either a proof of such a bound for every n, or, for some fixed n, v, D, a sequence of manifolds satisfying all three hypotheses with b_2 unbounded.

A family with only a lower Ricci bound and unbounded b_2 (the Perelman examples the authors cite) does not answer the question negatively. The question needs the two-sided bound |Ric| ≤ n − 1, and the authors note the answer is already negative once that is weakened.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1406.6534'
PDF_SHA256 = '0ffa6f2917a4679bfeab207e6050739c80e26f30f62a715d3bab8e071ed8d4d1'
EVIDENCE = [(62, 'should expect a bound on the second Betti number'), (62, 'the Ricci tensor is weakened to a lower bound')]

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
