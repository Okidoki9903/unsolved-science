"""An open problem concerning the Diophantine equation $a^x+b^x=c^z$

Proved in the paper: Theorem 2 as restated above, using a lower bound for linear forms in two logarithms due to Laurent, Mignotte and Nesterenko, and Theorem 1 under m > 2r/π by elementary methods. Reported from [1], not proved here: the answer to a question (not reproduced in the excerpts) is 'yes' for r = 3 or 5. The excerpt prints Theorem 1's residue class identically to Theorem 2's (probably a lost negation sign), so only Theorem 2 is restated here.

Recast as a reproduction of Theorem 2 (PDF page 2). Let r > 1 be odd with r ≡ 1 (mod 8), m ≡ 2 (mod 4), m > 41r^(3/2), and c = m²+1 prime, with a = |V(r)|, b = |U(r)| where V(r)+U(r)√−1 = (m+√−1)^r. Prove that a^x + b^y = c^z in positive integers has only (x,y,z) = (2,2,r). Success means excluding every other triple, including those with y odd. The excerpts do not state which cases remain open, so no residual open problem is asserted here.

Uniqueness among solutions with x and y both even (Lemma 7) is not enough: Lemma 4 forces only 2 | x, so odd y needs a separate argument. For r = 9 the bound is m > 41·27 = 1107, so m = 10 (c = 101, prime) falls outside Theorem 2.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://doi.org/10.5486/pmd.2006.3006'
PDF_SHA256 = '267e434c321a6bba5f8aa92a9dd8dc4df2dc9b85c507bea546a04471483f7797'
EVIDENCE = [(2, 'given by Laurent, Mignotte and Nesterenko'), (7, 'odd prime power, then (1) has at most one')]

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
