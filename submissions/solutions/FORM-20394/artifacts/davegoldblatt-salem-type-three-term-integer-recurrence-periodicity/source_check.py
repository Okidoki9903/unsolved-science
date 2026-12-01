"""Finiteness and periodicity of beta expansions – number theoretical and dynamical open problems

Known per the survey: gamma = 0, 1, -1 are trivial, and affirmative answers exist for certain quadratic gamma (Kouptsov-Lowenstein-Vivaldi; Akiyama-Brunotte-Petho-Steiner). The statement for general |gamma| < 2 is posed as open.

Following Problem 9 (page 5), let gamma be a real number with |gamma| < 2 and consider integer sequences (a_n) satisfying 0 <= a_n + gamma*a_(n+1) + a_(n+2) < 1 for all n. Prove that every such sequence is eventually periodic, for every gamma in the stated range. The source poses this as a statement to prove; it would be refuted by a single gamma with |gamma| < 2 together with one integer sequence satisfying the inequality that is not eventually periodic. Success is a proof covering all |gamma| < 2, or such a counterexample.

A proof for gamma in {0, 1, -1} does not count, since the source calls these the trivial cases. A proof for individual quadratic values of gamma does not settle the problem either: the source already records affirmative answers for certain quadratic gamma, and the statement is universal over all |gamma| < 2 and over all integer sequences satisfying the inequality.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://acirm.centre-mersenne.org/item/10.5802/acirm.2.pdf'
PDF_SHA256 = 'cc6988e55508328e4977e98eca7bec811b583b558a5ac655f2a5be73cccadcdd'
EVIDENCE = [(5, 'This easy-looking problem seems quite hard except for trivial cases'), (5, 'affirmative answers are known for certain quadratic')]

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
