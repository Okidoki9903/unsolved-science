"""Classification of Finite Groups: Recent Developements and Open Problems

Reported in the survey: Eick and Moede [17] count, but do not list, the groups of order p^n*q for n <= 5; Theorems 1 and 2 (Higman, Sims, Pyber) are asymptotic estimates for the number of groups of order n. Posed as open (Problem 6): an explicit listing for n <= 5, and extension of the determination to n = 6 and n = 7 for general primes p != q. The excerpt does not say that individual orders in these families, such as 192, are unresolved.

For distinct primes p and q (the family p^n*q requires p different from q) and each n <= 7, give explicit representatives of the isomorphism types of groups of order p^n*q, uniformly in p and q (Problem 6, Section 7). Following the survey, first make the counting proofs of [17] constructive for n <= 5, then extend to n = 6 and n = 7. Success is a listing, for example by parametrized presentations, that contains each isomorphism type exactly once and whose size for n <= 5 agrees with the counts of [17].

Order 192 = 2^6*3 is one instance of the n = 6 case, and page 4 names it as one of two hard orders up to 200 until 1990. Handling that single order, or any fixed pair (p, q), does not meet Problem 6, which ranges over all prime pairs. A count without a list for n <= 5 merely repeats [17].

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://link.springer.com/content/pdf/10.1007/s10208-024-09688-1.pdf'
PDF_SHA256 = '1f02c04ac4cc5ae973009beed5557e3c5d979b9981b84980b776c1c4c917ef5c'
EVIDENCE = [(11, 'does not list them. The proofs in the paper could perhaps be made constructive'), (4, 'remained the two difficult orders')]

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
