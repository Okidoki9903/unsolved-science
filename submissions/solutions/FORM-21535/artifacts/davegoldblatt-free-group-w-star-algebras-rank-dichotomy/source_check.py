"""Unsolved Problems in Group Theory. The Kourovka Notebook

Reported as known, with citation: the all-or-nothing dichotomy (F. Radulescu, Invent. Math. 115 (1994), Corollary 4.7). Open in this edition: which alternative holds; no answer is printed after the problem.

Scope the card to the page 75 question: for free groups F_k and F_l of ranks k ≠ l in {2,3,...,aleph_0}, decide whether W*(F_k) and W*(F_l) are isomorphic, where W*(G) is the completion of the group algebra CG named in the problem's comment. Success is either an isomorphism or a proof of non-isomorphism for at least one pair k ≠ l. The dichotomy cited there (Radulescu, Corollary 4.7) is a known input, not the target.

By the cited dichotomy, either all the W*(F_k) are isomorphic or they are pairwise non-isomorphic. A proof for a single pair such as ranks 2 and 3 therefore settles every pair, and a claim of isomorphism for some pairs but not others must be rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1401.0300'
PDF_SHA256 = 'b7027dd8e29cc5b187304f4bb0f3bddb30839089c44967f5fadaa4c0e5e60dc7'
EVIDENCE = [(75, 'is an appropriate completion of the group algebra'), (75, 'are pairwise non-isomorphic (F. Radulescu, Invent. Math.')]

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
