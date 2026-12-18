"""Infinite totally positive matrices: some open problems

Cited as proved: the alternating-vector criterion for finite matrices (Theorem 1.4) and surjectivity for infinite ones (Theorem 2.2). Open: conditions for injectivity and invertibility. The zero-count inequality of Problem 4.12 is a separate open question.

Following Problem 2.4 (p. 3): let A be an infinite totally positive matrix indexed by J0 × K0 that is bounded from ℓ^∞(K0) to ℓ^∞(J0) and whose range contains a uniformly alternating vector, so that A is onto by Theorem 2.2. State an explicit additional hypothesis and prove that it makes A one-to-one, hence invertible on bounded sequences. Success requires a verifiable condition with proof that the p. 3 example violates; restating Theorem 2.2 or the finite criterion of Theorem 1.4 is not a solution.

The matrix displayed just before Problem 2.4 is totally positive and onto ℓ^∞(Z), yet the sequence c with c_l = δ_{-1,l} lies in its kernel, so any proposed condition must fail on it. For finite n×n totally positive matrices, by contrast, Theorem 1.4 makes the existence of an alternating image vector equivalent to invertibility.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://link.springer.com/content/pdf/10.1007/s44146-026-00264-3.pdf'
PDF_SHA256 = 'a8461b414520e4bcc063d5162aaa3dd3e32020fbff23ab8b7331cc98bbe77047'
EVIDENCE = [(3, 'is in the kernel of A'), (3, 'The range of A contains a uniformly alternating vector')]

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
