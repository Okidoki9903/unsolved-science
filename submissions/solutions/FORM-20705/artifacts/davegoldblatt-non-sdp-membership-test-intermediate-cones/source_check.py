"""Separating Cones defined by Toric Varieties: Some Properties and Open Problems

Proved here: each C_i is closed (Theorem 2.1), hence equals its bidual. Cited from [13]: the non-spectrahedral-shadow result and identity (7). Open: the membership test (Open Problem 1) and the dual-cone descriptions (Open Problems 2-4).

Take the filtration from sums of squares C_0 to the positive semidefinite cone C_{k(n,d)-n} for forms in n+1 variables of degree 2d, and an index i for which C_i is a strictly separating intermediate cone in the paper's display (6). Give a procedure that decides, for an input form f, whether f lies in C_i (Open Problem 1, Section 3.1). The preferred form of success is a criterion stated as an intrinsic property of a Gram matrix representing f, ideally numerically efficient.

A proposal that writes a strictly separating intermediate cone C_i as the feasible region of a semidefinite program, that is, as a spectrahedral shadow, must be rejected: the paper cites [13, Theorem D] that no strictly separating intermediate cone in (6) is a spectrahedral shadow and concludes that Open Problem 1 needs tools other than semidefinite programming. The excerpts state this obstruction only for the strictly separating intermediate cones in (6), so both the obstruction and Open Problem 1 concern exactly those indices i; nothing is asserted here about other cones in the filtration.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2411.06468'
PDF_SHA256 = '3dd569e4c656795053670bf5615fa7c2d2be1724d53c419594b7a0652ad36e3c'
EVIDENCE = [(9, 'Provide a membership test for'), (9, 'not a feasible region of a semidefinite programming problem')]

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
