"""KAM theorems and open problems for infinite-dimensional Hamiltonian with short range

Reviewed as established: Fröhlich–Spencer–Wayne tori under super-exponential action decay, Pöschel's weakening, and Yuan's finite-dimensional tori and quasi-periodic breathers. Open as posed in the source: the polynomial-decay case.

Take the Hamiltonian H = Σ ω_j I_j + ε Σ f_<i,j> on Z^d with analytic coupling of order O(I²) that is short range (exponentially decaying in |i − j|) or finite range. Decide Problem 1 (page 3): for small ε and a large-probability set of frequencies ω as in Theorem 1, is there an invariant infinite-dimensional torus near initial actions I_j^0 ≈ |j|^(−M) for some large M > 0? Success is an existence theorem with explicit M and frequency set, or a proof that no such tori exist under stated hypotheses.

Tori with actions decaying like exp(−|j|^(d+α)) (Theorem 1) or exp(−(log|j|)^(1+α)) (Pöschel's weaker restriction) do not answer the question, because both decay faster than every power of |j|. The N-dimensional tori of Theorem 2 do not count either, since they are finite-dimensional.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1212.4559'
PDF_SHA256 = '041388f8fee66770f91941523d7bc54b3589817d73b6969b4d50a0cfd21c9601'
EVIDENCE = [(3, 'KAM tori for the initial conditions with polynomial'), (3, 'look like to be of finite dimension')]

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
