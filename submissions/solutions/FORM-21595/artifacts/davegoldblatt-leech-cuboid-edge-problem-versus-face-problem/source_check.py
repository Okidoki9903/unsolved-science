"""On two of John Leech's unsolved problems concerning Rational cuboids

MacLeod establishes Problem 1.2 for all classical rational cuboids with an explicit rational T derived from the parametrisation; Problem 1.1 is left unsolved, the computational search being evidence of scarcity rather than an impossibility proof.

Settle Leech's Problem 1.1 (equation (1.3), page 2). Either find a classical rational cuboid (X,Y,Z,A,B,C) with X^2+Y^2=A^2, X^2+Z^2=B^2, Y^2+Z^2=C^2 (equation (1.1), page 1) together with T such that T^2-X^2=E^2, T^2-Y^2=F^2, T^2-Z^2=G^2, or prove that no classical rational cuboid admits such a T. The paper states the problem over the positive rationals in the abstract and over the integers on page 2. Success = an explicit witness (X,Y,Z,A,B,C,T,E,F,G) with positive edges satisfying all six identities exactly, or an impossibility proof.

A candidate that returns T making T^2-A^2, T^2-B^2 and T^2-C^2 squares is rejected as an answer here, since that is Problem 1.2, already proved for every classical rational cuboid; and even a genuine Problem 1.1 solution would still need X^2+Y^2+Z^2 to be a square before any perfect cuboid followed.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://doi.org/10.3336/gm.50.2.02'
PDF_SHA256 = 'cb74a3a3459961e5969e5de8256f1b83826e214f710656bdf4d0b4f21bbbcdbb'
EVIDENCE = [(6, 'All classical rational cuboids where'), (2, 'If either Problem 1.1 or Problem 1.2 has a solution')]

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
