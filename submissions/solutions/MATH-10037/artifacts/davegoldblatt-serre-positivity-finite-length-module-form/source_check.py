"""Serre's positivity conjecture that if R is a commutative regular local ring, and P, Q are prime...

The preprint claims the full conjecture, including ramified mixed characteristic. Its Section 1.1 attributes to Serre the equicharacteristic, unramified, and power-series-over-complete-DVR cases. The excerpt gives no independent verification, and its only quantitative lower bound is Corollary 1.2, under dim T <= 1.

Restate the card as a status audit of Theorem 1.1 of the preprint 'Positivity of Serre's Intersection Multiplicity' (OpenAI, September 23, 2026). The statement is: for a commutative Noetherian regular local ring R of dimension d and nonzero finitely generated R-modules M, N with length(M tensor N) finite and dim M + dim N = d, the alternating sum of lengths of Tor_i(M,N) is strictly positive. Success is an independent verification of that proof with no restriction on characteristic or ramification; the card's prime case is M = R/P, N = R/Q with R/(P+Q) of finite length added as a hypothesis.

Illustration not taken from the preprint: in k[[x,y,z,w]] with P=(x,y), Q=(x,z), the dimensions are 2+2=4 but R/(P+Q) is one-dimensional, so the Tor lengths are infinite and chi is undefined. The card's wording admits this pair; the finite-length hypothesis of Theorem 1.1 excludes it.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Positivity-of-Serres-Intersection-Multiplicity-September-23-2026/paper.pdf'
PDF_SHA256 = '7985cfbc11547cf659efdd6abc076a0c0371e9a38e8026aa09b23cbb042af917'
EVIDENCE = [(1, 'without a restriction on characteristic or ramification'), (1, 'The support condition makes every term finite')]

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
