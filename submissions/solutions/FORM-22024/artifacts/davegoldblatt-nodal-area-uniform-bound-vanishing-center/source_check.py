"""Nodal sets of Laplace eigenfunctions: proof of Nadirashvili's conjecture and of the lower bound in Yau's conjecture

Proved by the author: Theorems 1.1 and 1.2 (lower bounds) and the corollary that a non-constant harmonic function in R^3 has zero set of infinite area. The excerpt claims no upper bound and poses no open question.

Reproduce Theorem 1.2 (p.1): for a C^∞ Riemannian manifold M and a geodesic ball B of radius 1, show there is c>0 depending only on M and B such that every harmonic h on B vanishing at the centre of B satisfies H^{n-1}(Z_h ∩ B) ≥ c. Success means one constant valid for all such h simultaneously. The eigenfunction form (Theorem 1.1, c√λ ≤ H^{n-1}(Z_u ∩ B) for λ>λ0) is a separate target, linked by the passage to harmonic functions that p.1 describes.

The constant function h ≡ 1 is harmonic with empty zero set, so the bound is false without the vanishing-at-centre hypothesis and a correct formulation must reject that case. A proof giving a positive bound that depends on h is also insufficient, since Theorem 1.2 asserts c depends on M and B only.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1605.02589'
PDF_SHA256 = '9dd90ae348a701f2bdc6f0d1f11fc1f097fb1bc8efd54dea74560995d92c9015'
EVIDENCE = [(1, 'harmonic function h on B that vanishes at the center'), (1, 'zero set of h has an infinite')]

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
