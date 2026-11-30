"""Solved and unsolved problems in generalized notions of amenability for Banach algebras

The survey records the implication under a central approximate identity (from [18]) and leaves the general case open. It also notes that all known approximately amenable Banach algebras have a bounded approximate identity.

Let A be an approximately amenable Banach algebra; decide whether A must be pseudo-amenable (Question 3, p. 6). By Theorem 2.6(1) the hypothesis is equivalent to A♯ (the paper's notation) being pseudo-amenable, so the question is whether pseudo-amenability passes from A♯ down to A. Success is a proof for all Banach algebras or one explicit counterexample. By the paper's remark, an approximately amenable Banach algebra with no two-sided approximate identity would be a counterexample, which ties this to Question 4.

An abelian algebra cannot be a counterexample, because the implication is proved whenever A has a central approximate identity. The algebra ℓ1 does not bear on the question either: it is boundedly pseudo-amenable but not approximately amenable, which only shows the converse implication fails.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1207.4511'
PDF_SHA256 = '095ddf198e54cf905b8d558c64636924e88befb7302dcc51a5e81be4a584f8db'
EVIDENCE = [(6, 'Does approximate amenability imply pseudo-amenability'), (6, 'if the algebra has a central approximate identity')]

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
