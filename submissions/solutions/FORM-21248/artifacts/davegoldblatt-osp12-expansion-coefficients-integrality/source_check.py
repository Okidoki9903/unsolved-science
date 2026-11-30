"""Concept of a veritable osp(1$|$2) super-triangle sum rule with 6-$j^S$ symbols from intrinsic operator techniques: an open problem

The author proves Theorems 1 and 2 (vanishing tensor products) and checks integrality at the lowest π. Integrality in general (Conjecture 1) and the Q-P relation (Conjecture 2) remain conjectural.

For osp(1|2) with parameters c0 and d0, let P^π(λ,κ) be the polynomials governing tensor products of the operators S^λ and S^κ. Expand them over binomials in (c0+d0^2) and d0^2 with coefficients x^π_m(λ,κ), which satisfy the symmetry (8.5) under exchange of λ and κ. Prove Conjecture 1 (packet page 17), that every x^π_m(λ,κ) is an integer, uniformly in π, m and the ranks, or exhibit one explicit non-integral coefficient. Success is a general proof or a single verified counterexample.

A table of integer values of x for the lowest π is insufficient: the paper already has that and describes it as agreement, not proof. A proposed closed form for x that violates the symmetry (8.5) under swapping λ and κ is rejected even if it is integer-valued. Re-deriving the zero tensor operators of Theorems 1 and 2 does not address the conjecture.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/0811.2175'
PDF_SHA256 = 'b8782b3e76251e8eba9326661c665e03fb06293e0a48e4fa0ea35544b3e6b539'
EVIDENCE = [(17, 'a reasonable and weak conjecture agreeing with'), (18, 'Exactly as for Theorem 1 this result implies')]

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
