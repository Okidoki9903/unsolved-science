"""Developments and open problems on chiral polytopes

Established in the excerpt: either all left (respectively right) Petrie paths of a chiral polytope are polygons or none is; the right path lengths of K correspond to the left path lengths of its enantiomorphic form; the lengths agree for odd d (Proposition 4.2). Open: whether polygonality can differ between the left and right classes.

Following Problem 9 (PDF p.9): decide whether there is a chiral d-polytope K whose left Petrie paths (those associated with the Petrie map r_{d−1}r_{d−2}···r_0 of the monodromy generators) are polygons while its right Petrie paths (associated with r_{d−1}r_{d−2}···r_2 r_0 r_1) are not. Success is an explicit chiral polytope with both properties verified, or a proof that polygonal left Petrie paths force polygonal right Petrie paths for every chiral polytope.

Proposition 4.2's equality of left and right Petrie path lengths for odd d does not settle the question, which asks whether the walk is a polygon and not how many edges it has. A regular polytope is not a witness, since the source notes all its Petrie paths are equivalent under the automorphism group.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://amc-journal.eu/index.php/amc/article/download/183/179'
PDF_SHA256 = '2c57a14838248bcd1e413f5f6e32a6cea56eb39245831c6de0d964ded9bfb906'
EVIDENCE = [(9, 'whose left Petrie paths are polygons, but whose'), (9, 'left Petrie paths of its enantiomorphic form')]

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
