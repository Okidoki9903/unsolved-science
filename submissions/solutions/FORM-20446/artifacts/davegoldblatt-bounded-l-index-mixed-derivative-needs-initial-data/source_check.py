"""Progress in the open problems in theory of functions of bounded index

Shown in the source: for b1 = (1,0), b2 = (0,1) and g ≡ 0, an explicit family of entire solutions with unbounded L-index in directions (1,0) and (0,1) for every positive continuous L, hence the stated need for initial conditions. Other directions b* and general g are not addressed in the excerpt. Problem 3 and Conjecture 1 are reported solved and Conjecture 2 only partially; the conditioned version of Problem 2 is not resolved in the excerpt.

Amend Problem 2 (page 2). Given an entire g of bounded L-index in directions b1 and b2, specify side conditions on solutions (the source says initial conditions are needed) together with a positive continuous L* and a direction b*, such that every entire solution of ∂²F/∂b1∂b2 = g meeting those conditions has bounded L*-index in direction b*. Success is a theorem with explicit conditions, L* and b*, whose hypotheses exclude the page-2 example.

Test case: b1 = (1,0), b2 = (0,1), g ≡ 0 and F(z1,z2) = f(z1) + h(z2), where f(0) = h(0) = 0 and both have zeros of unbounded multiplicity. The source states F has unbounded L-index in directions (1,0) and (0,1) for every positive continuous L, so any claim covering all entire solutions with b* among these directions is false; the excerpt says nothing about other directions.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://doi.org/10.15330/ms.49.1.109-112'
PDF_SHA256 = '64901877072b29286b9ca686f29250d730347262c64769010ffbc34dadac0798'
EVIDENCE = [(2, 'entire functions with unbounded multiplicities of zeros'), (2, 'problem also requires initial conditions to certainly describe behavior')]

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
