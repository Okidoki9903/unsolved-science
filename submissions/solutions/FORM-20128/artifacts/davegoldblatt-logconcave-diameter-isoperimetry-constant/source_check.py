"""Recent Progress and Open Problems in Algorithmic Convex Geometry

Theorem 15 and its s-concave extension for s ≥ −1/(n−1) are proved results, and the task is reproduction, not a new problem. The excerpt says nothing about s below −1/(n−1). Its printed definition of s-concavity says concavity in s, where concavity in x is evidently meant.

Reproduce Theorem 15 (PDF p.10): let f: R^n → R_+ be logconcave with support of diameter D and induced measure π_f. Show that for every partition of R^n into measurable sets S1, S2, S3, π_f(S3) ≥ (2 d(S1,S2)/D)·min{π_f(S1), π_f(S2)}, equivalently Φ_f ≥ 2/D. Success is a complete proof or formal verification with constant 2/D, valid in every dimension n and for all such partitions.

For an s-concave density with −1/(n−1) ≤ s < 0 that is not logconcave, the constant 2/D must not be claimed. The source's Theorem 16 gives the inequality for that class only with the right-hand side reduced by a factor of 2.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://drops.dagstuhl.de/opus/volltexte/2010/2852/pdf/6.pdf'
PDF_SHA256 = 'cd20380f4453adcd7f37677f0efde8e3cbb591ec0782dcc51e0bab8f04ff4d26'
EVIDENCE = [(10, 'be a logconcave function whose support has diameter'), (10, 'with only a loss of a factor of 2')]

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
