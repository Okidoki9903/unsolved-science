"""Unsolved problems in visibility graphs of points, segments, and polygons

The survey reports as proved: ω ≤ 3 gives planar, 3-colourable graphs; an ω = 4 example needs 5 colours; no bound in terms of ω exists at ω = 6. The upper bound of 5 colours for ω ≤ 4 is listed as open in this 2012 survey.

Let P be a finite set of points in the plane, collinearities allowed, and let G be its visibility graph: two points are adjacent exactly when the segment joining them contains no other point of P. Following Open Problem 4 (PDF p.6), prove that clique number ω(G) ≤ 4 forces chromatic number χ(G) ≤ 5. Success is a proof valid for every finite point set, or an explicit point set with ω(G) = 4 whose visibility graph is verified to need 6 colours.

The survey's Figure 6(a) point set has ω = 4 and needs 5 colours, so a claimed bound of 4 colours is rejected. Pfender's Lemma 3 gives point sets with ω = 6 and arbitrarily large χ, so any argument that would also apply at ω = 6 must be wrong.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1012.5187'
PDF_SHA256 = 'eeb476f2cde336d9b9ceabae6940513b9f812aef9b3b433ee0d060ae86b46725'
EVIDENCE = [(6, 'between the clique number and chromatic number in visibility graphs'), (6, 'proved that the conjecture does not hold')]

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
