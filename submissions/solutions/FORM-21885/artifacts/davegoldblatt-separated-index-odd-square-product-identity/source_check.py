"""Combinatorial Identities Related to Eigen-Function Decompositions of Hill operators: Open Questions

Proved: Proposition 1 (walk sums for step set {±2, ±4}) and Proposition 3. Open per the source: Question 2 for larger step sets and Question 5. The excerpt omits the definitions of the walk weight h and the walk sets needed to state those in full.

Reproduce Proposition 3(a) (PDF page 3): for fixed integers 1 <= k <= m, show that the sum over integer k-tuples -m < i_1 < ... < i_k < m with |i_s - i_r| >= 2 for s != r of the product over s of (m^2 - i_s^2) equals the sum over 1 <= j_1 < ... < j_k <= m of the product over s of (2j_s - 1)^2. Success is a proof valid for all such k and m, labelled as verification of a known identity and kept separate from Question 2.

For m = 2, k = 2 the only admissible tuple is (-1, 1), giving 3*3 = 9, which equals the right side 1^2 * 3^2 = 9. Dropping the separation condition would add (-1,0) and (0,1), each contributing 12, and the identity would fail, so the gap condition is essential.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1210.0835'
PDF_SHA256 = '8bd0234af7bda7987a3e3ed460a57b17f5ddda2d7783628e90ef76e7efdea17e'
EVIDENCE = [(3, 'one derives the following (Theorem 8 in [2])'), (3, 'where the left sum is over all indices')]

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
