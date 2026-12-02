"""Weakly associative functions and means - new examples and open questions

Established: Theorem 1 (PDF p.8) shows that the piecewise quasiarithmetic means (4) are weakly associative. Corollaries 1 and 2 hold conditionally on Conjecture 1. Open: Conjecture 1 itself. Separately open are Problem 1 and Conjecture 2 on the continuous solutions of the paper's equation (1) (PDF p.13), with homogeneous counterpart Problem 2 for equation (6) (PDF p.15). The abstract also raises an open question on the functional equation g(g(−t)+t) = g(−g(t)) + g(t), which comes from translative weakly associative functions.

Let M(x,y) = Σ_{k≥1} Σ_{j=0..k} a_{k−j,j} x^{k−j} y^j be a formal power series over R or C with no constant term and a_{1,0} ≠ a_{0,1}. Prove or refute that M(M(x,y),x) = M(x,M(y,x)) holds as an identity of formal series only when M(x,y) = a_{1,0} x + (1 − a_{1,0}) y (Conjecture 1, PDF p.6). Success is either a proof that all coefficients of degree ≥ 2 vanish and that a_{0,1} = 1 − a_{1,0}, or an explicit non-linear series satisfying the identity.

Theorem 1's mean (4) with φ the identity uses weight a when x ≥ y and weight b when x < y. It is weakly associative (PDF p.8). When a ≠ b and a + b ≠ 1 it is non-symmetric and non-linear. It is not a counterexample: it is piecewise linear with a kink along x = y, so it is not a formal power series and lies outside Conjecture 1. If a + b = 1, it is symmetric. A symmetric series such as x + y + xy satisfies the identity trivially but is excluded by a_{1,0} ≠ a_{0,1}.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://link.springer.com/content/pdf/10.1007/s00010-025-01228-8.pdf'
PDF_SHA256 = 'cd005df9d7b887b7f0c8206e231462cd2bfbf49ed078284825c6cccdc3683a4d'
EVIDENCE = [(6, 'The two-variable formal power series M of the form'), (8, 'an increasing continuous function, and a, b some real numbers')]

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
