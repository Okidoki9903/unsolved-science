"""A Review On Some Concepts and Open Questions In Neutrosophic Algebraic Structures

The review only poses the problem. The excerpt proves the homomorphism and AH-ideal statements (Theorems 3.1-3.4) and does not show the multiplication rules or any partial result on units.

Given a ring R with identity and its refined neutrosophic ring R(I1,I2), with multiplication as fixed in the source's Section 3 definition, determine the group of units U(R(I1,I2)) as asked in Open problem (2) on PDF page 8. Success is an explicit criterion for when an element is invertible, plus an identification of U(R(I1,I2)) up to isomorphism in terms of data of R, valid for every such R rather than for selected examples.

Theorem 3.1 gives a ring homomorphism from R(I1,I2) to R(I) whose kernel is identified with (R,+) only as an additive group. An answer that reads off the units from U(R(I)) and this kernel is insufficient, because an additive isomorphism does not determine which preimages of a unit are invertible.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://hal.science/hal-03214631/document'
PDF_SHA256 = 'febd52df75273405e5af44f53811aedb75b5a46f3a99598a818697c6f85b5a5b'
EVIDENCE = [(8, 'Describe the algebraic structure of the group of units'), (6, 'is isomorphic to the additive group')]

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
