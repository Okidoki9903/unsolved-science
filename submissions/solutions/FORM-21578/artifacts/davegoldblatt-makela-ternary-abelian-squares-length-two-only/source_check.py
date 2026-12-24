"""Solved and unsolved problems about abelian squares

The survey states the conjecture as open and reports only finite computational evidence. The proved analogue it cites (infinite binary words with only the squares aa, bb, abab) concerns ordinary squares, not abelian ones.

Target Conjecture 0.3 (Mäkelä). An abelian square is a factor uv whose halves have equal Parikh vectors, P(u) = P(v). Decide whether there is an infinite word over a three-letter alphabet {a,b,c} whose only abelian square factors have length two, so that only aa, bb and cc can occur. Success is either an explicit infinite word (for example a morphic word) with a proof that every abelian square factor has length two, or a proof that no such infinite word exists.

Rampersad's ternary word of length 3160, whose only abelian squares are aa, bb and cc, does not settle the conjecture because it is finite. A word that avoids only ordinary squares also fails: abba is not an ordinary square but is an abelian square of length four, since P(ab) = P(ba).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1802.04481'
PDF_SHA256 = 'd68915546f6a5bd5cd1a5af32e00d338689fb4499e248c146b2108967d587345'
EVIDENCE = [(6, 'exist infinite ternary words containing no abelian'), (6, 'word of length 3160 wherein the only abelian squares are')]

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
