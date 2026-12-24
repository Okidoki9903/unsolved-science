"""Factorization results for left polynomials in some associative real algebras: State of the art, applications, and open questions

Theorem 3 is established and classical. The authors announce later generalizations without the division-ring condition, but the excerpt neither states nor proves them.

Reproduce Theorem 3 (p. 4): let R be a finite-dimensional associative real involutive algebra with involution γ that is a division ring and satisfies ν(a) = γ(a)a = aγ(a) real for all a. Show that every monic polynomial C in R[t] of positive degree whose maximal real polynomial factor is 1 admits a factorization in the sense of Definition 2, that is, C = (t − h1)(t − h2)···(t − hn) with all h_i in R. This is a known result; the excerpt does not show the paper's open questions.

An argument that inverts an arbitrary nonzero element as γ(r)/ν(r) is valid only under hypothesis a). Once the division-ring condition is dropped, r is invertible exactly when ν(r) ≠ 0, so a nonzero r with ν(r) = 0 breaks that step, and Theorem 3 as stated does not cover such algebras.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1803.06194'
PDF_SHA256 = '0ca8b4a35161c012255ad99945fde1cdd5343dac0d78f855dc64ee5e7596514c'
EVIDENCE = [(4, 'Theorem 3 does not present a new result'), (4, 'the condition that R is a division ring')]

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
