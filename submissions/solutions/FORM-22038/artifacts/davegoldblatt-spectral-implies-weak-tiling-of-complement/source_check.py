"""The Fuglede conjecture for convex domains is true in all dimensions

Proved: Theorems 1.1, 1.2, 1.3 and 1.5, giving spectral if and only if tiling for convex bodies in R^d. Already known (page 1): the conjecture was disproved for general sets, and the 'tiling implies spectral' direction was known for convex bodies. Nothing in the excerpt is posed as open.

Reproduce Theorem 1.5 (page 4). Given a bounded measurable set Ω in R^d such that L^2(Ω) has an orthogonal basis of exponential functions, construct a positive, locally finite measure μ with 1_Ω * μ equal to the indicator of the complement of Ω almost everywhere. Success is a proof for all such Ω with no convexity assumption. The convex case of Theorem 1.1 then also needs the steps that weak tiling forces a convex polytope (Theorem 4.1) and that belts have 4 or 6 facets (Theorem 1.3).

An argument concluding that every bounded measurable spectral set properly tiles space by translations must be rejected. Page 4 notes that spectral sets exist which cannot tile, so without extra hypotheses such as convexity only the weak, measure-valued conclusion holds.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1904.12262'
PDF_SHA256 = '888074b00aa6edf2739bd4e6c70b3e190e3e074c34e9fa9476139bc650970f21'
EVIDENCE = [(4, 'admits a weak tiling by translates of'), (4, 'examples of spectral sets which cannot tile by translations')]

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
