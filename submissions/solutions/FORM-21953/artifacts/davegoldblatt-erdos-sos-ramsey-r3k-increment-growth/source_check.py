"""On Some Open Questions for Ramsey and

Only the bounds 3 <= Delta_k <= k are known (the lower bound via Theorems 2.1.2 and 2.1.3). Both limit questions remain open. The report notes that [35] argued a better understanding of Delta_k may come from studying R(K3, Kk - e) relative to R(3,k).

Let Delta_k = R(3,k) - R(3,k-1). Determine whether Delta_k -> infinity, and separately whether Delta_k/k -> 0, as k -> infinity (Problem 2.1.1, Erdős–Sós 1980). Success is a proof or disproof of either limit statement; only the bounds 3 <= Delta_k <= k are currently known.

A proof of Delta_k <= k does not count: the report calls it obvious, because the maximum degree of a (3,k)-graph is at most k-1. The lower bound 3 already follows from Theorems 2.1.2 and 2.1.3. Settling one limit also leaves the other open.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.cs.rit.edu/~spr/PUBL/sur14.pdf'
PDF_SHA256 = 'b984d4b4773ed2ff48bf8f78737b5786e0916bb202e0ef21bc6e2424f8f223d1'
EVIDENCE = [(5, 'The upper bound k is obvious since the maximum degree'), (5, 'The lower bound of 3 looks misleadingly simple')]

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
