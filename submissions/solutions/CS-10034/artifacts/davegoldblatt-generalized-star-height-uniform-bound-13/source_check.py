"""Generalized star-height problem

The preprint asserts the uniform upper bound 13, independent of alphabet and automaton. It does not determine the least uniform bound and gives no language shown to need height above one. The source does not show peer review.

Status audit of Theorem 1.1 (PDF page 1): for every finite alphabet Σ and every regular language L ⊆ Σ*, the minimum height h_Σ(L) is at most 13. Expressions are built from 0, 1, letters, union, concatenation, complement relative to Σ*, and Kleene star; only star raises height, and expression length is unrestricted. Record this as a reported, not independently verified, affirmative answer to uniform boundedness. The residual open task is to decide whether h_Σ(L) ≤ 1 for every regular L, where success is a proof or a specific regular language with a proof that no height-one generalized expression denotes it.

A language whose ordinary star height (expressions without complement) is 2 does not answer the residual question. The page-1 introduction notes that a lower bound for complement-free expressions need not survive adding complement, so any lower bound must be proved in the model with complement.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Finite-Monoid-Computations-and-a-Uniform-Generalized-Star-Height-Bound-September-25-2026/Finite-Monoid-Computations-and-a-Uniform-Generalized-Star-Height-Bound-September-25-2026.pdf'
PDF_SHA256 = '3bf9877aaa27427d668f5ae5b3e31396ed49079677956c6f2a9e83b872b4b405'
EVIDENCE = [(1, 'generalized regular expression of star height at most thirteen'), (1, 'It does not settle whether height one always suffices')]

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
