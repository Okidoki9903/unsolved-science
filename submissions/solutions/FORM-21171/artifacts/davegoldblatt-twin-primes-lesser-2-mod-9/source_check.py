"""An Observation About the Digital Root of the Twin Primes, Few Conjectures and an Open Problem on Primes

The paper tabulates only the first 100 lesser twin primes and reports the counts 33/35/32. Conjectures 1–5 are stated without proof. So is the open problem: is p = 23 the only prime below which the six digital-root classes 1, 2, 4, 5, 7, 8 of odd primes have equal counts?

For primes p > 3 with p + 2 also prime, prove that infinitely many have digital root 2, that is, p ≡ 2 (mod 9) (Conjecture 1, p.1). Success is an unconditional proof. Such a proof would in particular imply the twin prime conjecture. The analogous statements for classes 5 and 8 are Conjectures 2 and 3.

Two weaker results do not settle Conjecture 1. First, infinitely many primes p ≡ 2 (mod 9) follow from Dirichlet's theorem, but that says nothing about p + 2 being prime. Second, a proof of the twin prime conjecture alone does not suffice either, because all but finitely many lesser twin primes could lie in classes 5 and 8. The residue class 2 (mod 9) must itself contain infinitely many lesser twin primes.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://vixra.org/pdf/1405.0200v1.pdf'
PDF_SHA256 = '586c8408503e420de3f0484a71cad5ec986d8c67d09d4f9748037d8c33bc72b4'
EVIDENCE = [(1, 'Conjecture 1:'), (2, 'and 32 have the digital root equal to 7')]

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
