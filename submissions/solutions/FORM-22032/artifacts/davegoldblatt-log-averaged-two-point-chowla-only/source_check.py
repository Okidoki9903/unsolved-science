"""THE LOGARITHMICALLY AVERAGED CHOWLA AND ELLIOTT CONJECTURES FOR TWO-POINT CORRELATIONS

Proved: log-averaged two-point Chowla (Thm 1.2) and log-averaged Elliott under a non-pretentiousness hypothesis (Thm 1.3, Cor 1.5). Not proved: unaveraged Conjecture 1.1 and higher-order correlations.

Reproduce Theorem 1.2: for natural numbers a1, a2 and integers b1, b2 with a1·b2 − a2·b1 ≠ 0, and any ω with 1 ≤ ω(x) ≤ x tending to infinity, show that the sum over x/ω(x) < n ≤ x of λ(a1·n+b1)·λ(a2·n+b2)/n is o(log ω(x)), where λ is the Liouville function. Success is this weighted estimate for every such ω. The separate residual question is Conjecture 1.1: the unweighted sum over n ≤ x is o(x), for all k.

The unweighted estimate that the sum over n ≤ x of λ(n)·λ(n+1) is o(x) is the k = 2 case of Conjecture 1.1, not Theorem 1.2. The theorem controls only the 1/n-weighted sum over a window whose ratio ω(x) tends to infinity, so a submission proving (1.3) cannot be credited with the unweighted statement.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1509.05422'
PDF_SHA256 = '467329ae414b669808555fddf131be3bc07025777ae3af8ccdea6e98db6722e9'
EVIDENCE = [(2, 'one averages in x rather than in'), (2, 'a quantity depending on x that goes to infinity')]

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
