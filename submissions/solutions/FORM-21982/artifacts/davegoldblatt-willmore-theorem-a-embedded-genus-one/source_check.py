"""The Min-Max theory and the Willmore conjecture

The authors prove Theorems A and B and deduce the Willmore conjecture. The excerpt identifies no residual open question; genus zero is excluded from the hypotheses, not left open.

Formalize and verify Theorem A (page 3): for every embedded closed surface Σ of genus g ≥ 1 in the round 3-sphere S^3, the Willmore energy W(Σ) (as defined in the paper's introduction, invariant under conformal maps of S^3) satisfies W(Σ) ≥ 2π², with equality exactly when Σ is the Clifford torus up to conformal transformations of S^3. Success is a checked derivation of the inequality and the rigidity statement, together with the page 3 reduction of the non-embedded case through the Li–Yau bound W ≥ 4πk for an immersion covering some point at least k times.

An immersed non-embedded torus lies outside Theorem A's hypothesis, yet it cannot be a counterexample because Li–Yau gives W ≥ 8π > 2π². A formulation with equality only up to isometries (the equality class of Theorem B for area) would be wrong for W, since conformal images of the Clifford torus have the same energy.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1202.6036'
PDF_SHA256 = '0883144a55cf857c2de850c08c2c1e67de2c06b661b399154a3a20538c585294'
EVIDENCE = [(3, 'is the Clifford torus up to conformal transformations of'), (3, 'implies the Willmore conjecture because Li and Yau')]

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
