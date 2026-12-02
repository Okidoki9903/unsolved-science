"""Artin's Primitive Root Conjecture – A Survey

The survey establishes that Conjecture 2 fails in the case g ≡ 1 (mod 4), t odd, g | t, and reports that Conjecture 3 holds under GRH and Conjecture 2 holds under GRH for g even, t odd. The unconditional Conjecture 3 remains open.

Take Conjecture 3 (PDF page 38). For squarefree g > 1 and a positive integer t, let N_{g,t} be the set of near-primitive-root primes of index t, i.e. primes p with residual index r_p(g) = t as used in the page's argument. Prove without GRH that N_{g,t} is finite exactly when g ≡ 1 (mod 4), t is odd and g | t. Also prove that in every other case N_{g,t} has a natural density equal to a positive constant, depending on g and t, times the t = 1 Artin density. A GRH-conditional proof reproduces what the survey says is already obtainable and does not count as resolving the conjecture.

Test g = 5, t = 5: g ≡ 1 (mod 4), t is odd and g | t, so the correct statement must give a finite set. Quadratic reciprocity makes 5 a square modulo every prime p ≡ 1 (mod 5), which forces r_p(5) to be even. A formulation asserting infinitude for all squarefree g and all t (Conjecture 2) is refuted by this pair.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/math/0412262'
PDF_SHA256 = '1ecb5c5ad18784d791c4bafa5b706049c3b52a54d762b5f5d7139ec06c80b188'
EVIDENCE = [(38, 'In general though, this conjecture is false, since in case'), (38, 'which on GRH can be shown to be')]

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
