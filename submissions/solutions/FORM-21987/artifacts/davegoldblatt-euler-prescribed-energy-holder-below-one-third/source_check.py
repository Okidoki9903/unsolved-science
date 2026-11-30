"""Onsager's Conjecture for Admissible Weak Solutions

The authors prove existence for every β<1/3 with prescribed energy, plus an h-principle (Theorem 1.3). The excerpt neither treats β=1/3 nor states an open question.

Reproduce Theorem 1.1 (PDF p. 2): given T>0, a smooth strictly positive e:[0,T]→R and any 0<β<1/3, construct a weak solution v of the incompressible Euler equations (1.1) on the periodic box T^3 with v in C^β(T^3×[0,T]) and ∫_{T^3}|v(x,t)|^2 dx = e(t). Success requires the energy identity at every t in [0,T], obtained through the iteration of Proposition 2.1 (PDF p. 4) or as a corollary of the h-principle Theorem 1.3.

Endpoint β=1/3: Proposition 2.1 needs a parameter b with 1<b<(1−β)/(2β), and at β=1/3 that upper limit equals 1, so no admissible b exists. A claimed C^{1/3} solution from this scheme is therefore rejected, while each fixed β<1/3 is accepted.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1701.08678'
PDF_SHA256 = '83a61224a59256a0d63cb4e115edf61300dd804256f66f0a10a07e27b3766e8d'
EVIDENCE = [(2, 'is a strictly positive smooth function'), (4, 'There is a universal constant M with the following property')]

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
