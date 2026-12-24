"""Dedekind sums, mean square value of L-functions at s = 1 and upper bounds on relative class numbers. A survey and open problems

Proved in the source: the cases m = 2 and m = 3 (via (4) and Lemma 8). Open: all m ≥ 4, where the conjecture rests only on numerical evidence.

Let m ≥ 2, let a, b ∈ ℤ with gcd(a,b) = 1, and let f = a^(m−1) + a^(m−2)b + … + b^(m−1) > 1. Define S(f) = 6 Σ_{k=0}^{m−1} s(a^k, b^k, f), where s(b,c,d) is the Dedekind–Rademacher sum, which equals s(b c*, d) with c* the inverse of c mod d. Prove Conjecture 15 for all m ≥ 4, or give an explicit (m, a, b) where S(f) falls outside the predicted residue class mod 3.

The quotient form is undefined at a = b = 1, while the expanded polynomial gives f = m. There the classical formula s(1,m) = (m−1)(m−2)/(12m) gives S(f) = (m−1)(m−2)/2, which lands in the predicted class for every m, so this degenerate family is not a counterexample; the statement should also say explicitly whether a = b is allowed.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://hal.science/hal-02111805/document'
PDF_SHA256 = 'f100f77201c63f5a19cac3ca414bee30239cef33b7f67e72b28b7effdd76be28'
EVIDENCE = [(15, 'Numerical computations suggest the following stronger conjecture'), (15, 'For m = 3, we have S(f ) = (f − 1)/2')]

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
