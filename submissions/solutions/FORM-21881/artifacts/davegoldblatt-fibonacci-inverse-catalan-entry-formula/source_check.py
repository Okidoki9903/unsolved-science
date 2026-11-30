"""Inverse relations in Shapiro’s open questions

The authors prove the recurrence (Theorem 3.2), the Catalan row sums (Corollary 3.4) and the closed form (Theorem 3.5). The excerpt identifies no residual open question; it omits the definitions of F_S and D.

Reproduce Theorem 3.5(a): with F_S the Fibonacci matrix of the second kind and D as defined in the paper, let [r_ij] = D(F_S)^{-1}D. Starting from Theorem 3.2(a) (r_00 = 1; for i >= 1, r_i0 = 0 and r_i1 = (1/i)*binom(2i-2, i-1); r_ij = -r_{i-1,j-2} + r_{i,j-1} for j >= 2), prove that for n >= j >= 1, r_nj = sum over t = 0..floor((j-1)/2) of (-1)^t * binom(j-1-t, t) * C_{n-1-t}, and that r_nj = 0 for n < j. Success is a complete derivation for all such n and j, labelled as verification of a known result.

At (n, j) = (1, 2) the recurrence gives r_12 = -r_00 + r_11 = -1 + 1 = 0, whereas the Catalan sum evaluated there would give C_0 = 1. The restriction n >= j is therefore essential, and a statement that drops it or omits r_00 = 1 is wrong.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1707.06590'
PDF_SHA256 = '431f6de07a7a0a6d943ba98d32b122251a963a5755c0dae6712dec3c3815079e'
EVIDENCE = [(8, 'main results as an answer to Q2'), (6, 'contains the recurrence relations for the entries of')]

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
