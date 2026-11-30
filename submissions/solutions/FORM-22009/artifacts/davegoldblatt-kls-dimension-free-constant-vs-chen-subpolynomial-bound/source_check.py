"""An Almost Constant Lower Bound of the Isoperimetric Coefficient in the KLS Conjecture

Proved in the paper: Theorem 1 for all log-concave densities on R^d and every integer ℓ ≥ 1, with a universal constant c. It is obtained from the compact-support case, Lemma 1 (PDF page 4), by passing to a compact set carrying most of the probability mass. Choosing ℓ ≈ (log d / log log d)^{1/2} gives the d^{-o_d(1)} dependence stated in the abstract. Reported from [12], not proved here: an upper bound on ψ(p) of the same form c/sqrt(ρ(p)), achieved by half-spaces. Conjectured and not proved: Conjecture 1, the lower bound with a single constant independent of d.

Open target, Conjecture 1 (packet page 2): show there is a constant c independent of the dimension d such that every log-concave density p on R^d has isoperimetric coefficient ψ(p) ≥ c / sqrt(ρ(p)), where ρ(p) is the spectral norm of the covariance matrix of p. Proved benchmark, Theorem 1 (packet page 3): for every integer ℓ ≥ 1, ψ(p) ≥ 1 / ([c·ℓ·(log d + 1)]^{ℓ/2} · d^{16/ℓ} · sqrt(ρ(p))). Success on the open target requires removing all dependence on d, and reproducing Theorem 1 does not count.

Theorem 1 with any fixed ℓ, or with ℓ chosen as a function of d, still carries a factor that grows without bound in d. It is therefore insufficient for Conjecture 1, which is uniform in d: one c for all dimensions, not one for each d.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2011.13661'
PDF_SHA256 = '06b9fda659e4e9bef53832ed7679010592910624539aafccb2b66b891e8691d1'
EVIDENCE = [(2, 'There exists a universal constant c, such that for any'), (3, 'We prove the following lower bound on the isoperimetric')]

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
