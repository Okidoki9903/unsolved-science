"""An algorithm for solving linear nonhomogeneous quaternion-valued differential equations and some open problems

The authors establish the solution structure (Theorem 3.1), the variation of constants formula (Theorem 3.2), and the initial-value and T-periodic corollaries (3.3, 3.4). Nothing in the excerpt is posed as open.

Reproduce Theorem 3.2 with Corollary 3.3 (pages 6–8): take A(t) ∈ H^{n×n}⊗R continuous on [a,b] and f(t) ∈ H^n⊗R as in Corollary 3.3, and let Φ(t) be a fundamental matrix of x' = A(t)x. Show that every solution of x' = A(t)x + f(t) equals Φ(t)q + Φ(t)∫_{t0}^{t} Φ^{-1}(s)f(s)ds for a constant quaternionic vector q, and that x(t0) = x0 forces q = Φ^{-1}(t0)x0. The t0 form is what the page-8 proof yields by substituting the initial value into (3.1). As extracted, display (3.3) shows Φ(t)Φ^{-1}(t)x^0 with no visible subscript and (3.1) writes the integral with dt, so this record relies on the substitution and not on those displays as printed. Success is a direct verification of the equation and the initial condition, with every product written in the stated order.

Evaluate the candidate at t = t0: the integral vanishes, so Φ(t0)q = x0 and q = Φ^{-1}(t0)x0. A formula with Φ^{-1}(t) in that slot reduces the first term to the constant x0, which fails the homogeneous equation unless A(t)x0 = 0.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1602.08713v2'
PDF_SHA256 = '8bf285df4f8e1d1513a8f01554fba91b4f2e2de0c7349807f0873cd38296ab05'
EVIDENCE = [(6, 'where q is a constant quaternionic vector'), (8, 'Substituting the initial value')]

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
