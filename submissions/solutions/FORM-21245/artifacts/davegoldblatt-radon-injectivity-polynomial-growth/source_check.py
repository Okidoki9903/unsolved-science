"""SOME OPEN PROBLEMS IN ANALYSIS

The paper only poses the question, with no proof or counterexample in the excerpt. The other problems in the paper (reaction-diffusion uniqueness, operator rank, Pompeiu) are separate tasks.

Input: a continuous f on R² satisfying three conditions. (2) f is in L¹ of every line α·x = p. (3) |f(x)| ≤ c(1+|x|^m) for some constants c > 0 and m ≥ 0. (4) The integral of f over every line equals 0. Settle Ramm's Problem 1 (p. 1): either prove that f ≡ 0, or exhibit a nonzero continuous f satisfying all of (2)–(4) simultaneously.

A uniqueness proof that assumes f has compact support or rapid decay does not answer the question, because (3) explicitly allows polynomial growth. Conversely, f ≡ 1 satisfies (3) with m = 0 but fails (2), since it is not integrable on lines, so it is not an admissible test case.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.math.ksu.edu/~ramm/papers/547.pdf'
PDF_SHA256 = '346fe22c5d7a4a557c246ca44e405f35a8dc0e7ca02f16f366c6c9862e86cbd3'
EVIDENCE = [(1, 'Problem 1: Does it follow from the assumptions'), (1, 'that f is a continuous function, and that')]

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
