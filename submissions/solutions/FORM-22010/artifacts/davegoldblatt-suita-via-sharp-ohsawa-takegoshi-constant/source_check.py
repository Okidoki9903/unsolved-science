"""Suita conjecture and the Ohsawa-Takegoshi extension theorem

The author establishes Theorem 1 with optimal constant and hence the Suita conjecture for bounded planar domains. The excerpt poses no residual open question, so the task is reproduction of a proved result.

Reproduce Theorem 1 (PDF page 2): let D be a bounded domain in C containing 0, Ω ⊂ C^{n-1} × D pseudoconvex, Ω' = Ω ∩ {z_n = 0}, f holomorphic on Ω' and φ plurisubharmonic on Ω. Construct a holomorphic extension F of f to Ω whose weighted L^2 norm ∫_Ω |F|^2 e^{-φ} is at most π/(c_D(0))^2 times ∫_Ω' |f|^2 e^{-φ}. Success also requires deriving c_D(0)^2 ≤ πK_D(0) from the case n = 1, Ω = D, φ = 0, f = 1, using the supremum definition of K_D on page 1.

An extension theorem with constant Cπ/(c_D(0))^2 for some C > 1 is insufficient. Applied to n = 1, φ = 0, f = 1 it gives only c_D^2 ≤ CπK_D, which is weaker than Suita's inequality (1).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://link.springer.com/content/pdf/10.1007/s00222-012-0423-2.pdf'
PDF_SHA256 = 'ce848e974c5383460342cd585e5e6c790c83fb92d4bd90409273a6765a92c703'
EVIDENCE = [(2, 'which in particular implies the Suita conjecture'), (2, 'bounded domain in C containing the origin')]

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
