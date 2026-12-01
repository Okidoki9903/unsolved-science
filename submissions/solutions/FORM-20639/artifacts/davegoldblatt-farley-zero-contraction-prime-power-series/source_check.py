"""QUASI-COMPLETENESS AND LOCALIZATIONS OF POLYNOMIAL DOMAINS: A CONJECTURE FROM "OPEN PROBLEMS IN COMMUTATIVE RING THEORY"

The author proves Anderson's conjecture for all fields and all v ≥ 2; Anderson had the countable case. The excerpt leaves nothing open and does not address v = 1.

Recast as a reproduction task for Theorem 3 (PDF page 2): for an arbitrary field k and v ≥ 2, construct a nonzero prime ideal Q of k[[X1,...,Xv]] with Q ∩ k[X1,...,Xv] = {0}. Then use Proposition 1 (PDF page 1), with the power series ring as the completion, to conclude that the localization at (X1,...,Xv) is not weakly quasi-complete. Success is a complete argument with no cardinality restriction on k; no residual open question is stated in the excerpt.

A proof that works only for countable k is insufficient, since Anderson had already settled that case. Farley's proof covers uncountable k by starting from the lemma's ideal P over the prime subfield K and expanding coefficients of g in a K-basis B of k.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://koreascience.or.kr/article/JAKO201606776010081.pdf'
PDF_SHA256 = '3d9082e3e3a41f3d8276c50ecb10cfbb862897b2170f212b0740426141ef099e'
EVIDENCE = [(2, 'We solve the above problem by proving the following'), (1, 'if k is countable. His proof depends on the')]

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
