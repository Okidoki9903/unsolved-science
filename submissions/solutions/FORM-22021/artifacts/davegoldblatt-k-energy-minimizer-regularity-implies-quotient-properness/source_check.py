"""Tian’s properness conjectures and Finsler geometry of the space of Kähler metrics

Proved: Conjecture 2.9 implies Conjecture 2.8, plus sharp properness theorems for Kähler–Einstein edge metrics and Kähler–Ricci solitons, where the regularity is already known. Conjecture 2.9 is posed as open in this 2015 source; check later literature before treating it as still open.

Reproduce Theorem 2.10: let (M,J,ω) be compact Kähler, G = Aut(M,J)_0, E the K-energy extended as its greatest d1-lower semicontinuous extension to the d1-completion E1 of H. Assuming every minimizer of E over E1 is smooth (Conjecture 2.9), prove the equivalence of (i) a constant scalar curvature metric exists in H, (ii) E is G-invariant and d_{1,G}-proper on H/G, and (iii) E is G-invariant and J_G-proper on H/G. Success is the full three-way equivalence, with the regularity hypothesis used explicitly and not claimed as proved.

The target is the quotient formulation, so a submission is out of scope if it derives an unquotiented properness statement for a manifold with aut(M,J) ≠ 0. The abstract reports counterexamples to Tian's original conjecture when continuous automorphisms are present. Conjecture 2.8 replaces that conjecture by requiring E to be G-invariant, with properness of its descent to H/G measured by d_{1,G} or J_G. Theorem 2.10 concerns only this quotient version. In the excerpts, the form without a quotient appears as Conjecture 1.2(i), stated under the hypothesis aut(M,J) = 0. A proof that drops the passage to H/G when automorphisms exist therefore does not reproduce Theorem 2.10.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1506.07129'
PDF_SHA256 = '5487f48d1d8298cf8378e55b4e2a5d3b774bc46d0ad7c1336f91598ac3868b1c'
EVIDENCE = [(5, 'to a purely PDE problem of regularity of minimizers'), (5, 'its descent to the quotient space')]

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
