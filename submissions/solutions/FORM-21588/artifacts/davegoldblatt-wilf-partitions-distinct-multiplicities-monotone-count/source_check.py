"""Partitions with Distinct Multiplicities of Parts: On An "Unsolved Problem" Posed By Herbert Wilf

The authors prove matching upper and lower bounds for ln f(n) (Lemmas 4.2 and 4.3). Lower-order terms of ln f(n), first-order asymptotics of f(n) itself, and monotonicity of f(n) are stated as open.

Let f(n) be the number of partitions of n in which the nonzero multiplicities of the parts are pairwise distinct (Wilf partitions, Theorem 3.1). Per Section 5, prove that f(n) <= f(n+1) for every positive integer n, or exhibit an n with f(n) > f(n+1). Success is a proof valid for all n (for instance an injection from Wilf partitions of n into those of n+1) or one explicit verified counterexample.

The obvious injection that adds one part of size 1 fails. The partition 2+2+1 of 5 has multiplicities 2 and 1 and is a Wilf partition, but 2+2+1+1 has multiplicities 2 and 2 and is not. Theorem 3.1 does not help either, since asymptotics of ln f(n) do not control consecutive values.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1203.2670'
PDF_SHA256 = '87eb9e3972e81f3e0614a2bcf58e4fdbb3701354b94440f559e55d8de92d7ad3'
EVIDENCE = [(5, 'have a proof that f (n) is nondecreasing'), (2, 'denote the number of partitions of n with distinct')]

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
