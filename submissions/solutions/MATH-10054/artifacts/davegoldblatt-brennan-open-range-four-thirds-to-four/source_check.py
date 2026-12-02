"""The Brennan conjecture

The preprint claims the whole open range 4/3<s<4 with no boundedness or boundary-regularity assumption, plus the sharp exponent B_S(−2)=1. Both endpoints fail by the Koebe example. At t=−1 its interpolation gives only exponent 1/2 with an arbitrary positive loss. The excerpt shows no peer review or independent verification.

Record as a reported theorem, not an open problem: per Theorem 1.1, for every simply connected W ⊂ C whose boundary in the Riemann sphere has at least two points, and every conformal bijection φ: W → D, the area integral of |φ′|^s over W is finite for each 4/3 < s < 4. The reviewer task is to verify the uniform estimate (1.2): for each ε>0 one constant C_ε bounds the inverse-square integral mean of f′ at radius r by C_ε(1−r)^(−1−ε) for all f in the schlicht class S and 1/2 ≤ r < 1. Success requires a constant independent of f, giving B_S(−2)=1 and then the area statement.

Corollary 1.2: for the Koebe function f(z)=z/(1−z)^2, the area integrals of |f′|^(−2) and |f′|^(2/3) over the disk diverge, so its inverse fails at s=4 and s=4/3. A correct card must state the open interval and reject any closed-endpoint version.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf'
PDF_SHA256 = '27a773e887282fd97d9de50d45c1a28b335713a4d2707d613f54a6a8ebc593bd'
EVIDENCE = [(2, 'simply connected domain whose boundary in the Riemann sphere'), (3, 'Its inverse therefore fails area integrability at both')]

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
