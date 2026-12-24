"""A survey of optimal polynomial approximants, applications to digital filter design, and related open problems

The survey records that the original Shanks Conjecture is false ([17], simplified in [25]) and states the restricted version for zero-free polynomial f as open; it proves neither direction.

Per Open Question 4 on PDF page 20, let f(z1, z2) be a two-variable polynomial with no zeros in the open bidisk D^2. Prove or refute that the optimal polynomial approximant of 1/f in the Hardy space H^2(D^2), in the survey's sense, has no zeros in D^2. Success is a proof covering every such f, or one explicit zero-free f together with an approximant that vanishes at a point of D^2.

A counterexample must use an f that is itself zero-free in D^2; the counterexamples in [17] and [25] refute the original Shanks Conjecture, and the survey says the weak version remains open despite them. An example whose f vanishes inside the bidisk violates the hypothesis and settles nothing.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2102.01725'
PDF_SHA256 = '76c78c5233855d544b112a06c6ab9530f95ae806c565136fd52d2b58cfa4dc7c'
EVIDENCE = [(20, 'weaker version of the Shanks conjecture remains open'), (20, 'A simplified counter-example can be found in')]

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
