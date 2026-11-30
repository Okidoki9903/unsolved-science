"""On an open problem of Feng Qi and Bai-Ni Guo

Author proves uniqueness of the maximiser, monotonicity and the bound for α(x), and the limit ≈ 0.298438. The excerpt does not show whether the optimal exponent in the Qi–Guo complete-monotonicity statement is thereby settled.

Reproduce Proposition 2.3 (PDF p. 4). For real x ≥ 1 and t ≥ 0 let τ(x,t) = (1/x)[t − (t+x+1)(t/(1+t))^(x+1)]. By Proposition 2.1 it has a unique maximiser t(x) in (0,x); set α(x) = τ(x,t(x)). Prove α is C^1 and nondecreasing on [1,∞) with 0 ≤ α(x) < x/(3x+1). Success is a proof for all real x ≥ 1, not only integer n.

The bound x/(3x+1) tends to 1/3, but Proposition 2.4(ii) (PDF p. 6) gives the limit of α_n as ℓ/(1+ℓ+ℓ^2) ≈ 0.298438 with ℓ ≈ 0.5577. A submission claiming the supremum of the maxima equals 1/3 is therefore rejected: the bound is strict and not asymptotically sharp.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1804.09966'
PDF_SHA256 = '661e342b08147e4975e8276afd4630c51766f6d9957d6cf59796c379157d664f'
EVIDENCE = [(4, 'is of class C 1 non decreasing on'), (6, 'the unique solution of the equation')]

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
