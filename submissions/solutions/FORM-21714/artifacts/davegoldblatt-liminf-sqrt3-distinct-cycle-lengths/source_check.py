"""Some unsolved problems on cycles

The survey reports proved bounds: lower bounds by Shi and Lai, and the Boros–Caro–Füredi–Yuster upper bound n + 1.98√n. Conjectures 1.4 to 1.6 are stated as open in the survey.

Let f(n) be the maximum number of edges of an n-vertex graph in which no two cycles have the same length. Prove Conjecture 1.5 of Section 1: the liminf as n → ∞ of (f(n) − n)/√n is at most √3. Success is an infinite set of n with a proof that every such n-vertex graph has at most n + (√3 + o(1))√n edges; a bound along a subsequence suffices, and a bound for all large n is not required.

Citing Theorem 1.2 (f(n) < n + 1.98√n for large n) does not settle it, because 1.98 exceeds √3 ≈ 1.732. New constructions in the style of Theorem 1.3 only bound the ratio from below, so they cannot prove the conjecture either.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1110.1144'
PDF_SHA256 = 'fa93cef714b8a4d8bb63689441aabe9c5f97f1428e8a400cea7f45de833dc9ce'
EVIDENCE = [(2, 'It would be nice to prove one'), (2, 'no two cycles have the same length')]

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
