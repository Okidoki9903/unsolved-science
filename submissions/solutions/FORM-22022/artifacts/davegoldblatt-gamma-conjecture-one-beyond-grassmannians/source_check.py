"""Gamma classes and quantum cohomology of Fano manifolds: Gamma conjectures

Proved: Gamma Conjectures I and II for projective spaces and Grassmannians. The paper mentions an announced proof for Fano 3-folds of Picard rank one. Posed but unproved in the source: Conjecture O and Gamma Conjecture I for general Fano manifolds.

Scoped open task (Conjecture 3.4.3): for a Fano manifold F satisfying Property O and lying outside the families settled in the paper, show that the principal asymptotic class A_F equals the Gamma class of F. Here A_F spans the one-dimensional space of flat sections of the quantum connection with the smallest asymptotics. Success is proportionality of A_F to the Gamma class, or equality after the normalization pairing A_F with the point class to 1. Property O must be verified or assumed explicitly for the chosen F.

A submission treating F = G(r,N) or projective space only reproduces Theorem 6.1.1 / Theorem 5.0.1 and is not progress on the open case. Demanding literal equality without fixing the scalar is ill-posed, since A_F is defined only up to a constant; the Grassmannian proof itself concludes A_G equals plus or minus the Gamma class.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1404.6407'
PDF_SHA256 = '1da84b21c82ceb89b2c4e5a02dc99943513f63f85ec75ea54d5d4678741ac014'
EVIDENCE = [(21, 'of flat sections with the smallest asymptotics'), (4, 'The grounds are not sufficient at the moment to claim')]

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
