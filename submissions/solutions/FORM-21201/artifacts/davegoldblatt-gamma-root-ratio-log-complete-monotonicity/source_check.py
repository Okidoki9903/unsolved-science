"""A note on an open problem

Proved: sufficient conditions on (0,∞) (Theorem 1) and on (−1,0) (Theorem 2), plus Theorem 3 for a related function G. Not established in the excerpt: necessity, one pair valid on all x > −1, or the absolute/regular/convex variants.

Reproduce Theorem 1 (page 3): for F(x) = Γ(x+1)^(1/x)/(x+β)^α with α ≥ 1 and 0 ≤ β ≤ 1, prove that (−1)^n (log F)^(n)(x) > 0 for all x > 0 and n ≥ 1, and deduce strict complete monotonicity of F on (0,∞). The residual question from Open Problem 1 should be stated separately: necessary conditions on (α, β), and the absolute, regular and convexity variants, none of which the excerpt settles.

No single pair (α, β) is covered by both theorems. Theorem 1 needs α ≥ 1 and β ≤ 1 on (0,∞), while Theorem 2 needs β > 1 and α ≤ 2β/(1+2β) < 1 on (−1,0), so claiming a parameter pair that works on all of x > −1 overstates the paper.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://journals.math.tku.edu.tw/index.php/TKJM/article/download/1184/687'
PDF_SHA256 = 'a3eb8cf6966bff5401c9a2917d930d1d470d49bf346767fba38cceba633dcd0e'
EVIDENCE = [(3, 'defined by (7) is strictly logarithmically completely monotonic'), (2, 'completely (absolutely, regularly) monotonic (convex) with')]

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
