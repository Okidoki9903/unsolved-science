"""Some open problems on the classical function space $L_1$

Known per the survey for any complemented E in L1: E* is isomorphic to l-infinity, E contains a copy of l1 complemented in L1, and E is isomorphic to L1 if it contains a copy of L1. The full dichotomy is stated as open in this 2005 survey.

Let E be an infinite-dimensional complemented subspace of L1. Decide Problem 5 (p. 5): must E be isomorphic to L1 or to l1 (equivalently, to an L1(nu)-space)? The source records that E is isomorphic to L1 whenever it contains a subspace isomorphic to L1. The residual task is therefore to show that every complemented E containing no isomorphic copy of L1 is isomorphic to l1, or to construct a complemented E isomorphic to neither space.

An argument using only properties shared by Lp for 1 < p < infinity, p not 2, must fail, because the source records uncountably many mutually non-isomorphic complemented subspaces there. An uncomplemented subspace of L1 isomorphic to l1 or L1 (which exists per [10]) is not a counterexample, since the question concerns complemented subspaces only.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://doi.org/10.30970/ms.24.2.173-191'
PDF_SHA256 = 'e46611073f40d774b22307125025955626200768e0bd4a855333c7d21bf266f3'
EVIDENCE = [(5, 'these examples are the only possible ones'), (5, 'uncountably many mutually non isomorphic complemented')]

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
