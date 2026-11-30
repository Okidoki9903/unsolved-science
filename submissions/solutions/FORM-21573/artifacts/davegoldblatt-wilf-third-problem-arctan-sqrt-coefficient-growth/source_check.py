"""Asymptotic Rational Approximation To Pi: Solution of an "Unsolved Problem'' Posed By Herbert Wilf

The author proves the exponential growth rate (Theorem 2.3) and a full additive asymptotic expansion (Theorem 2.4). The excerpt states no residual open question.

Reproduce Theorem 2.3. Let a_n be the coefficient of z^n in the generating function f(z) of Theorem 2.3, built from an arctangent and the square root of 2e^(-z) - 1, on the arctan branch fixed in Lemma 2.2 (take the exact display of f from the paper). Show a_n = R^(-n) h(n) with R = |ln 2 + 2πi| and limsup |h(n)|^(1/n) = 1. Success is a complete proof that uses the analyticity region of Lemmas 2.1 and 2.2; a numerical plot such as Figure 2 only illustrates the claim.

A submission claiming a_n divided by the cosine-type leading term tends to 1 must be rejected. Page 5 says the expansion is additive, not multiplicative, because the cosine factor comes arbitrarily close to 0 and lower-order terms then dominate.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://dmtcs.episciences.org/2777/pdf'
PDF_SHA256 = '357a7f62ac417812537f545ae5691e016ae7afd61508896d7c9cdf802ac9ae7d'
EVIDENCE = [(3, 'and h(n) is a subexponential factor'), (5, 'the cosine is occasionally extremely close to 0')]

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
