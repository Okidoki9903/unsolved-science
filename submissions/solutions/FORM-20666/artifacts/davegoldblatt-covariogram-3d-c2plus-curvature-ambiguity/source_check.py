"""SOME OPEN PROBLEMS REGARDING THE DETERMINATION OF A SET FROM ITS COVARIOGRAM

Established (Theorem 2.1, PDF page 4): plane bodies that are not strictly convex, not C¹, or have two opposite C² arcs are determined. The three-dimensional C²₊ case is open; the author only identifies what the boundary asymptotics yield.

Take Problem 5 (PDF page 9). Let K be a convex body in R³ with C² boundary and strictly positive Gaussian curvature, and g_K(x) = V₃(K ∩ (K+x)). Decide whether g_K determines K up to translation and reflection within this class. Success is a proof of determination for all such K, or two bodies in the class with equal covariograms that are not translates or reflections of each other.

Recovering the data in (5.1) is insufficient: for each normal u it gives only the unordered pair of Gaussian curvatures at x(u) and x(−u), plus a sum over the two points of reciprocals of the paper's quantity k, so it does not say which value belongs to which point. A pair K and −K is not a counterexample, since determination is only claimed up to reflection.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/148/127'
PDF_SHA256 = '91a5cc13fe4f01d034487865d3c7e05db49155c77072f6570064dd228b8b7c0d'
EVIDENCE = [(9, 'Solve the covariogram problem in the class of three-dimensional'), (9, 'the proof does not even start')]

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
