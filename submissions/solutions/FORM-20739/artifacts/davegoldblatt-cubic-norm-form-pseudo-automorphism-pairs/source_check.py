"""Algebraic functions with Fermat property, eigenvalues of transfer operator and Riemann zeros, and other open problems

The excerpt reports that [2] treats the case f ≡ h, with a solution list that is cut off in the excerpt, and that Zannier solved the analogous problem for a^2 + b^2. The general pair (f, h) for this cubic form is posed as an open problem.

Following Problem 7 on page 4: let T(a,b,c) = a^3 − b^3 − c^3 − 3ab^2 − 3ac^2 + 3abc + 6b^2c − 3bc^2, the norm form of Q(α) in the integral basis {1, α, α^2 − 2}, where α is a root of X^3 − 3X + 1. Determine all pairs of functions f, h from Z to C with T(f(a), f(b), f(c)) = h(T(a,b,c)) for all integers a, b, c. Success is a complete list of admissible f with a proof of completeness. Here h is determined only on the set of values of T and is arbitrary elsewhere.

T(1,1,1) = −1, so the constant f ≡ 1 with h ≡ −1 on the values of T solves the equation. Because T is homogeneous of degree 3, f(n) = 2n with h(m) = 8m solves it as well. Neither pair has f ≡ h, so a classification that only reproduces the f ≡ h list from [2] is incomplete.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1609.09842'
PDF_SHA256 = '51104b1683927e2be60ff1daefaaf92897148e05444bf89780e6e7203a0217df'
EVIDENCE = [(4, 'is an integral basis of the ring of integers'), (4, 'In [2] it is shown that if')]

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
