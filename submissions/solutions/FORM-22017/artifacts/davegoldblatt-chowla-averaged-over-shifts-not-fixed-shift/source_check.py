"""An averaged form of Chowla’s conjecture

Proved: the averaged correlation bound with explicit decay, and the averaged short exponential sum estimate of Theorem 1.3. Open per the source: Chowla for any fixed tuple with k≥2. The authors state their method cannot gain much more than 1/log H.

Reproduce Theorem 1.1: for the Liouville function λ, fixed natural k, and any 10 ≤ H ≤ X, bound the sum over 1 ≤ h1,...,hk ≤ H of the size of the correlation sum of λ(n+h1)···λ(n+hk) over 1 ≤ n ≤ X by O_k((log log H / log H + 1/log^{1/3000} X) H^k X), as displayed in (1.2). Success is a bound that gives o(H^k X) whenever H = H(X) tends to infinity. The pointwise statement for one fixed tuple must be flagged separately as the open conjecture.

The fixed-shift sum of λ(n)λ(n+1) over n ≤ X being o(X) is not delivered. Theorem 1.2 only gives, for H = H(δ), the bound δX for all but at most H^{1−δ/5000} shifts |h| ≤ H, without saying which shifts are exceptional. With H bounded, the factor log log H / log H does not tend to zero.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1503.05121'
PDF_SHA256 = '8a2633b1594615fe0c340bbca01ad059be5bd66d3495bd028e7e9d2264f1e688'
EVIDENCE = [(2, 'For any natural number k, and any'), (2, 'our methods cannot produce a gain much larger than')]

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
