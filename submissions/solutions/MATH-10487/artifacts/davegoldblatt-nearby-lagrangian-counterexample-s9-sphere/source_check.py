"""Nearby Lagrangian conjecture

The preprint claims to refute the unrestricted conjecture over one high-dimensional product of spheres. It gives no explicit N and does not classify other bases. The source shows no peer review.

Attributed to the preprint (Theorem 1.1): for some sufficiently large even N, exhibit a closed, exact, smoothly embedded Lagrangian L in T*(S^9 × S^(N−1)) with L diffeomorphic to the base, such that no compactly supported Hamiltonian isotopy carries the zero section to L. Success means this non-isotopy for one explicit base family, with base and L connected and simply connected. Separate residual items: an explicit admissible N, smaller dimensions, and bases other than this product of spheres.

A claimed counterexample over S^2 must be rejected: the paper notes that Hind's theorem, the projection theorem, and the classification of closed surfaces settle the closed exact case over S^2 positively. So the counterexample is specific to the base, not a statement about all bases.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-the-nearby-Lagrangian-conjecture-September-23-2026/paper.pdf'
PDF_SHA256 = 'ce7a208ddd7ef666a814114a9c92bbb782eda8ea82e21502f7624709539a9a34'
EVIDENCE = [(1, 'is diffeomorphic to the base but is not Hamiltonian isotopic'), (2, 'gives the closed exact case over S2')]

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
