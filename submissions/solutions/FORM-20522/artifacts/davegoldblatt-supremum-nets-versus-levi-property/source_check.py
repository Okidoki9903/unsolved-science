"""Increasing sequences in ordered Banach spaces – New theorems and open problems

Proved: the Levi property is equivalent to norm convergence of every increasing net with a minimal upper bound (Theorem 2.1). Open: the same conclusion from the weaker hypothesis about nets with a supremum; positive in every class listed in Examples 2.9.

Open Problem 2.5: let X be an ordered Banach space in which every increasing net that has a supremum x converges in norm to x. Decide whether X must satisfy the equivalent assertions of Theorem 2.1, that is, whether every increasing net that is order bounded from above is norm convergent. Success is a proof for all ordered Banach spaces, or one explicit space X with an increasing order bounded net that is not norm convergent while every increasing net with a supremum converges to it.

A vector lattice cannot serve as a counterexample. By Examples 2.9(a), every increasing net with a minimal upper bound there has a supremum, so the hypothesis yields the already-proved minimal-upper-bound condition of Theorem 2.1. Any counterexample must contain an increasing net with a minimal upper bound that is not a smallest upper bound, and the author reports knowing no such net when the cone is normal.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2409.19768'
PDF_SHA256 = '353756794bcd02bc7e9d295162b4798c9c615c5409925664e894739e97320d65'
EVIDENCE = [(6, 'increasing net in X that has a supremum'), (8, 'a minimal upper bound but not a smallest upper')]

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
