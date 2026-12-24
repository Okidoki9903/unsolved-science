"""Proof of the fundamental gap conjecture

The authors establish the sharp gap bound for convex potentials on convex domains in every dimension, plus a comparison theorem for potentials satisfying (5). Nothing in the excerpt is left open; the task is to reproduce a proved theorem.

Reproduce Corollary 1.4 (PDF page 4): for −Δ + V with Dirichlet boundary conditions on a compact convex domain Ω ⊂ R^n of diameter D and V weakly convex, prove λ1 − λ0 ≥ 3π²/D². The route is Theorem 1.3: when V and a one-dimensional potential Ṽ satisfy the paper's relation (5), the gap on Ω is at least the gap of −d²/dx² + Ṽ on [−D/2, D/2]. Success requires all dimensions n, arbitrary convex Ω with no symmetry assumption, and the exact constant 3π².

Results recorded on PDF page 2 as earlier partial cases do not count. These are: the one-dimensional case (Lavine, Theorem 1.2; Ashbaugh–Benguria, Theorem 1.1, for symmetric single-well potentials), and the highly symmetric higher-dimensional cases (Bañuelos–Méndez-Hernández with V ≡ 0; Davis and Bañuelos–Kröger for Ω ⊂ R² symmetric with respect to both axes and convex in x and y). A proof must cover every dimension n and every compact convex Ω without symmetry assumptions. A constant smaller than 3π² is strictly weaker and does not count. For n = 1 and constant potential the gap equals 3π²/D², the equality case of Theorem 1.1, so 3π² cannot be improved.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1006.1686'
PDF_SHA256 = 'fd03aaf47f3d18c5e65923b5ad6a71181deafd173ab65ee5b5a59b3d82b69fce'
EVIDENCE = [(4, 'is weakly convex, then the spectral gap has the bound'), (2, 'the conjecture has been proved for some highly')]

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
