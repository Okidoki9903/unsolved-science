"""Solutions of two open problems on inequalities involving trigonometric and hyperbolic functions

The authors prove Theorem 3.1 for x > 0 and p >= 2 as an answer to a problem posed by Bagul et al. in 2019. The excerpt does not show the second solved problem or any remaining open question, so none is asserted.

Reproduce Theorem 3.1: for every real x > 0 and every p >= 2, show sinh(px)/(px) + p*sinh(x)/x > 1 + p*cosh(x). Following the paper, this is equivalent to positivity on x > 0 of f(x) = sinh(px) + p^2*sinh(x) - p*x - p^2*x*cosh(x), obtained by power series expansion. Success is a complete proof, or a formal verification, covering all x > 0 and all p >= 2 with strict inequality.

The hypothesis p >= 2 is scope-critical. Expanding the paper's f at 0 (my check, not a claim of the paper) gives leading coefficient p^2(p-2)/6 on x^3, so for 0 < p < 2 the inequality fails for small x > 0. At p = 2 that term vanishes and strictness rests on the x^5 term, so a proof using only the leading term is insufficient.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.scielo.cl/pdf/cubo/v26n3/0719-0646-cubo-26-03-431.pdf'
PDF_SHA256 = 'ccf3778d79a798abd5c17858547b2cb6bf3afa243cdc8002317a33f051ee24b4'
EVIDENCE = [(4, 'using power series expansion and some trigonometric identities'), (4, 'let us consider the following function')]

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
