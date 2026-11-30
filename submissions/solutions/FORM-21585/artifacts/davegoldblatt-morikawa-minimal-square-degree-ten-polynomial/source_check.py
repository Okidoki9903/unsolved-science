"""Morikawa’s Unsolved Problem

The minimizing parameter x_m satisfies the degree-ten polynomial of Proposition 4.4 (PDF page 19). The minimum side length is μ(r)=z(x_m). Theorem 5.4 (PDF page 23) rules out a formula by radicals in the radius r for μ on any infinite subset of [1,∞).

Reproduce Proposition 4.4. For fixed radius r >= 1 with k = sqrt(r), let x_m be the unique minimum point of the function z of Proposition 4.2 on the interval (1 - 1/sqrt(2), 1), so the minimal side length is mu(r) = z(x_m). Show that x_m is a root of the polynomial f4(f1 f7 + f2 f6 - 2 f3 f5)^2 - (f3^2 f4 + f5^2 - f1 f4 f6 - f2 f7)^2, with f1 to f7 as listed on page 19. Success is a derivation or symbolic check from z'(x_m) = 0, together with the reduction to configuration Con6 from Proposition 3.17.

An arbitrary root of the degree-10 polynomial is not an answer. The polynomial condition is necessary only, and the correct statement selects the root that is the unique minimum point of z in (1 - 1/sqrt(2), 1), where z decreases before x_m and increases after it.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2008.00922'
PDF_SHA256 = '67509b865faa33dc3b0f42153dbb84a12f6b3c3999be250561b11b6e82168fa8'
EVIDENCE = [(19, 'is a root of the 10th degree polynomial'), (23, 'Theorem 5.4. There is no infinite subset')]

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
