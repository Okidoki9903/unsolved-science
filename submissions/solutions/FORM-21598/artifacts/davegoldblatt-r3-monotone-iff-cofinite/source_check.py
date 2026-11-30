"""Some solved and unsolved problems in combinatorial number theory, ii

Proved in [23]: if R3 is eventually increasing, (n − A(n))/log n cannot tend to infinity. Conjectured and open in the source: R3 eventually increasing exactly when A contains all integers from some point on.

Let A be an infinite set of positive integers and R3(n) the number of solutions of a+a'=n with a,a' in A and a ≤ a' (Section 2, PDF pages 3-4). Decide the Problem 4 conjecture (PDF page 5): R3(n) is increasing from some point on if and only if A contains {n0, n0+1, ...} for some n0. Success is a proof, for every such A, that eventual monotonicity forces A to contain all large integers, or an explicit A omitting infinitely many integers with R3 eventually increasing. Restating the [23] bound that (n − A(n))/log n cannot tend to infinity does not count.

The same statement with R2 (a < a' strictly) in place of R3 is false by the paper's own Problem 3: there is an infinite A with A(n) < n − c n^(1/2) and R2 increasing. An argument that never uses the diagonal terms a = a' would also prove the R2 version, so it must be rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.impan.pl/shop/publication/transaction/download/product/107961?download.pdf'
PDF_SHA256 = '4fdba8cdc59f768f8fd0c69324684bbe2ada168faadad0990a456e68c6df935e'
EVIDENCE = [(5, 'if and only if A contains all the integers'), (4, 'we showed that there is an infinite set A')]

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
