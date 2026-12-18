"""The Parisi ultrametricity conjecture

Proved: ultrametricity of the overlap distribution for any measure satisfying the Ghirlanda–Guerra identities. Per the abstract this yields the conjecture for Sherrington–Kirkpatrick and mixed p-spin models in the thermodynamic limit. The excerpt poses no open question.

Reproduce Theorem 1 (p. 2): let G be a random probability measure on the unit ball of a separable Hilbert space satisfying the Ghirlanda–Guerra identities (1.1), and let R_{l,l'} be the scalar products of an i.i.d. sample from G. Show E⟨I(R_{1,2} ≥ min(R_{1,3}, R_{2,3}))⟩ = 1, so that three replicas almost surely satisfy the distance inequality (1.4). Success is a proof for every such G (the paper goes through the invariance of Theorems 2–3 and the support-extension step of Theorem 4), not a check on one model.

A non-random G charging three points of the unit ball whose pairwise distances form a scalene triangle draws three distinct replicas with positive probability and violates (1.4). This does not contradict Theorem 1, because by its contrapositive such a G cannot satisfy (1.1); a statement that drops the Ghirlanda–Guerra hypothesis is false.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1112.1003'
PDF_SHA256 = 'e0c29c79c56ce582f0419ebc83d19b121e51952c9a1b5d65148159907a00e0b9'
EVIDENCE = [(2, 'must satisfy the ultrametric inequality'), (2, 'if G satisfies the Ghirlanda-Guerra identities and if')]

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
