"""A proof of Onsager's conjecture

The author proves Theorem 1 for the 3D torus, and page 6 says the proof extends readily to dimensions d ≥ 3. The paper flags d = 2 and finite-energy whole-space solutions as not covered by its method.

Formalize and verify Theorem 1 (page 5): for any α < 1/3 there exist a velocity v in C^α in time and space and a pressure p in C^(2α) on R × (R/Z)^3 solving the 3D incompressible Euler equations weakly, with v nonzero and identically zero outside a finite time interval. Success is a checked statement and proof chain, including the short deduction that such a solution cannot have constant kinetic energy. Extensions that page 6 lists as open at the time of writing (dimension 2, finite-energy solutions on R^3, other fluid equations) are separate tasks whose current status must be checked against later literature.

The identically zero field has compact time support and conserves energy, so the nonzero requirement is what forces non-conservation and must not be dropped. The statement is existential for each fixed α < 1/3 and asserts nothing at α = 1/3, nor a single solution serving all exponents.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1608.08301'
PDF_SHA256 = '839c4adc573a79e8bc0feac147a1096dae2b3c2f0ba6d904aefe94ed03b05ceb'
EVIDENCE = [(5, 'such that v is identically 0 outside a finite time'), (6, 'lack of a suitable replacement for Mikado flows')]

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
