"""Problems 66 and 67 on sums of residue classes and primes of András Sárközy’s collection of unsolved problems

The authors establish negative answers to 66a) and 66b) and cite Shao's positive result for odd square-free m above density 5/8. This card is a reproduction of a proved counterexample, not an open question.

Reproduce the Section 2 counterexample to Problem 66a): for a sufficiently large prime p and m = 12p, let A consist of the reduced classes 12k+1, 12k+5, 12k+7 with 1 ≤ 12k ≤ m. Verify the paper's two claims: |A| ≥ 2φ(m)/3, so the density hypothesis |A| > (1/2 + ε)φ(m) holds, and A + A contains no class congruent to 4 modulo 12. Success is a complete proof that a fixed positive proportion of the even classes modulo m is missed, so 'almost all' fails.

The residues 1, 5, 7 have pairwise sums 2, 6, 8, 10, 0 modulo 12 and never 4, so the construction is accepted. Adding the fourth reduced class 11 gives 5 + 11 ≡ 4 (mod 12) and destroys the obstruction, so the choice of three classes is essential.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2508.02433'
PDF_SHA256 = '99c7d50e0a33979a3888178129d71f716f9014d1fd202c00be1cc725a0699bf7'
EVIDENCE = [(3, 'based on residue classes modulo 12'), (4, 'answers to Problem 66 a) and b) are both negative')]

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
