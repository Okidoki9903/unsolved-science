"""On Brezis-Nirenberg problems: Open questions and new results in dimension six

The paper proves new results in dimension six and recalls known ones. The N = 4, lambda-in-spectrum case is posed as open, not resolved.

Let Omega be a smooth bounded domain in R^4 and let lambda > 0 belong to the Dirichlet spectrum of -Delta on Omega. Decide Open question 3 (p. 8): does -Delta u = lambda u + |u|^2 u in Omega, u = 0 on the boundary (the critical exponent is 4 when N = 4), admit a sign-changing solution for every such lambda? Success is an existence proof covering every eigenvalue, or a domain and eigenvalue for which no sign-changing solution exists.

An argument that requires lambda not to be an eigenvalue only reproduces the known result of [16] and does not count; the whole question is the resonant case lambda in the spectrum. The Schechter-Zou theorem cited on the same page does not apply either, since it needs N >= 7.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2509.19863'
PDF_SHA256 = 'be057e424c4541ab76e21309de16fb9b4a0ef6198522d962b1a9c84de95ac017'
EVIDENCE = [(8, 'are there sign-changing solutions for every'), (8, 'existence of sign-changing solutions was proved for every')]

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
