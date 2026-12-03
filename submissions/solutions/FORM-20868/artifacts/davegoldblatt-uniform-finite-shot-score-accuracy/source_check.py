"""Quantum statistical learning theory: concepts, regimes, and open problems

The source establishes elementary Hoeffding-type shot-noise control for a fixed measurement on a fixed training set. It does not claim uniform control over measurement classes or any new generalization bound in this excerpt.

Reproduce Corollary 6.2: fix a measurement operator M with 0 <= M <= I and training states rho_1,...,rho_n. Each state is measured independently S times with the same M, giving estimators equal to the mean of S independent {0,1} outcomes with success probability Tr(M rho_i). Show that for every delta in (0,1), with probability at least 1 - delta, the maximum over i of the absolute difference between the estimator and Tr(M rho_i) is at most sqrt(log(2n/delta)/(2S)). Success is a complete derivation from the single-example concentration bound of Proposition 6.1 plus a union bound over the n examples.

The guarantee is for one fixed M. If M is selected using the same shot outcomes, or ranges over a class of measurements, the union bound over n examples no longer covers it and the stated bound is not justified. Raising S also does nothing for the gap between empirical and population risk, which the source attributes to n.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://link.springer.com/content/pdf/10.1007/s11128-026-05356-1.pdf'
PDF_SHA256 = '017b23d5d771a9829588ca67f53a9086c20fd2aeca052833253c1b0f8df5e6be'
EVIDENCE = [(15, 'is measured independently S times using the same'), (15, 'for a fixed measurement M, all n prediction scores')]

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
