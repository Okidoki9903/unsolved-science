"""Answers to the open problem on the stability of the general mixed additive and quadratic functional equations

The authors prove stability for beta < a+b < 2*beta and disprove it at the two endpoints, fully answering the question from [6]. The cases a+b < beta and a+b > 2*beta were already known from [6]. The excerpt leaves no part of Question 1.5 open.

Reproduce the affirmative part of the answer to Question 1.5 (PDF p.4). Setting of Proposition 1.4 (PDF p.3): X is a normed space, Y is a (beta, p)-Banach space, and f from X to Y satisfies ||D_lambda f(x, y)|| <= ||x||^a ||y||^b + ||x||^(a+b) + ||y||^(a+b) for all x, y, where a, b >= 0 and D_lambda f is as defined on PDF p.3. Show by the fixed point method that the stability conclusion of Proposition 1.4, stated there for a+b < beta, also holds when beta < a+b < 2*beta. The approximation bound and the exact conditions on lambda must be taken from the paper's theorem; the excerpt shows neither in full.

At a+b = beta and at a+b = 2*beta the paper gives counterexamples to the extension of Proposition 1.4 asked in Question 1.5. A claimed proof covering the closed range beta <= a+b <= 2*beta is therefore wrong; the affirmative statement requires both inequalities strict, beta < a+b < 2*beta.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.math.ubbcluj.ro/~nodeacj/download.php?f=252-ly-dun-24-0034-final-final.pdf'
PDF_SHA256 = '4e31467e98737943e58787bdce8fa70546fa9bf9b796769b6076cb54b84d0129'
EVIDENCE = [(4, 'Does Proposition 1.4 hold for'), (2, 'by fixed point method and two counterexamples')]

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
