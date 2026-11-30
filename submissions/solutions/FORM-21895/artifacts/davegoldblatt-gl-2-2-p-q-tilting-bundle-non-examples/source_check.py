"""An open question for d-tilting bundles on Geigle–Lenzing projective spaces

Established: M is a 2-tilting bundle on X, with an exact failure criterion for p = 2 (and one for p = q = 3, truncated in the excerpt). Problem 7.39 therefore has a negative answer in general; the excerpt poses no residual open question.

Reproduce Theorem 1.2(a). Take d = 2, n = 4, a Geigle–Lenzing complete intersection (R, L) of type (2,2,2,q) with q ≥ 2 over an algebraically closed field, J an upset restricted to the interval [s, s+δ], I its complement in that interval, and M the bundle built from I, J and S as in Theorem 1.2. Show that M is a 2-tilting bundle on X: a vector bundle that is rigid, generates D^b(coh X) as a thick subcategory, and has endomorphism algebra of global dimension at most 2. Then show that M fails to be a 2-tilting object in the stable category of L-graded Cohen–Macaulay R-modules exactly when J = [s + m·x_4, s + (q−2)·x_4] for some 1 ≤ m ≤ q−2.

For type (2,2,2,2) the range 1 ≤ m ≤ q−2 is empty, so by part (a) every M in the family stays 2-tilting in the stable category and gives no non-example. A non-example needs q ≥ 3 with J of the stated interval form, and it sits at n = 4 = d+2, just outside the proved positive range n ≤ d+1.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2503.16259'
PDF_SHA256 = '75c233bcf6ffce8a1770324a9cca2990030dc5a0b3271d2b430424bc45014b2d'
EVIDENCE = [(1, 'Naturally, they posed the following problem'), (2, 'then M is not a 2-tilting object in')]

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
