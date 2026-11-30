"""Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop

Known per the report: p > 1/2 for general and p > 1/4 for positive semidefinite systems at T_A = n^2, plus partial results for uniformly sparse A. Open: the optimal p, and whether any finite p works for T_A = nnz(A).

Following Problem 2.6 (p. 13): for an n x n linear system Ax = b, find the smallest p > 0 such that the system can be solved to high accuracy in soft-O(T_A * kappa_p) arithmetic operations. Here kappa_p is the p-averaged condition number of the singular values of A, as introduced in the paper just before Problem 2.6, and T_A is either n^2 or nnz(A). A solution must say which T_A it addresses and whether A is general or positive semidefinite. Success is an algorithm for a smaller p than is known, or a matching lower bound.

For T_A = n^2, an algorithm for any p > 1/2 (general systems) or p > 1/4 (positive semidefinite) only reproduces [DS25]. For T_A = nnz(A), a bound in terms of n times the maximum row sparsity does not qualify, because that matches nnz(A) only when A is uniformly sparse.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2602.05394'
PDF_SHA256 = '9b1200cc80cc69beca30ca2ee99139975364ab9863976be620258fc1dbc5462e'
EVIDENCE = [(13, 'number of the singular values of A, whereas'), (13, 'it is unclear that any such')]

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
