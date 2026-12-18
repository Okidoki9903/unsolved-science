"""Embedded minimal tori in S3 and the Lawson conjecture

The author establishes the full genus-one embedded case (Theorem 1). The excerpt poses no residual open question, so this is a reproduction target, not an open problem.

Reproduce or formally verify Theorem 1 (packet page 2): if F is a minimal embedding of a torus into the unit 3-sphere, then F is congruent to the Clifford torus, the set where x1^2+x2^2 = x3^2+x4^2 = 1/2. Success is a complete derivation that uses embeddedness explicitly. A natural checkpoint is Proposition 7 (packet page 9): for an embedded minimal torus, the function Psi = |A|/sqrt(2), where A is the second fundamental form, is strictly positive and satisfies Delta Psi - |grad Psi|^2/Psi + (|A|^2 - 2) Psi = 0.

Lawson's infinite family of minimal immersions of the torus and the Klein bottle into the 3-sphere must be rejected by the hypotheses. A statement that drops embeddedness, asserting rigidity for all immersed minimal tori, is false and is not what Theorem 1 claims.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1203.6597'
PDF_SHA256 = '5bc0ab68fa76ebb1e7c7339a14f71e881bc0fd18a466196649a5820d990e0d6e'
EVIDENCE = [(2, 'Then F is congruent to the Clifford torus'), (2, 'has constructed an infinite family of minimal immersions')]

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
