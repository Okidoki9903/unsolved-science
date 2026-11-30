"""On the Open Problem in the 2023 Simon Marais Mathematics Competition

The official solutions settled the case r > 0, the parity constraint, and pairs containing 1. The paper proves the full classification, using a reduction to r in Q(sqrt(n)) and a Lucas sequence. Nothing is left open in the excerpt.

Reproduce Theorem 2: let n be a positive integer that is not a perfect square. Show that positive integers (a, b) admit a real r with r^a + sqrt(n) and r^b + sqrt(n) both rational if and only if a = b or {a, b} = {g, 2g} for an odd positive integer g. Success requires both directions: a witness r for every listed pair and exclusion of every other pair. Treat this as verification of a proved result, not a new open problem.

The pair (2,4) must be rejected: it is {g,2g} with g = 2 even, and distinct a, b must have opposite parity. The pair (1,2) is accepted, with witness r = 1/2 - sqrt(n) giving r + sqrt(n) = 1/2 and r^2 + sqrt(n) = n + 1/4. That r is negative, consistent with r > 0 forcing a = b.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2610.30658'
PDF_SHA256 = '184b415bed9e16d0bd0d9b53598ab96fc4149e627a930a329dcecabe389af67f'
EVIDENCE = [(1, 'for some odd positive integer g'), (1, 'distinct a, b must have opposite parity')]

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
