"""Purity in Module Theory and Its Relatives: A Survey of Foundations, Recent Advances and Open Problems

The survey only states the conjecture and notes that results in [39] depend on it, such as S-pure injectives being closed under extensions iff every S-weakly cotorsion module is S-pure injective. The general case is open.

Following Problem 11.4, let R be a commutative ring and S a multiplicative subset such that the localization R_S has projective dimension at most 1 as an R-module. Let F be a flat R-module with F_S projective over R_S and F/sF projective over R/sR for every s in S. Decide whether F must be S-strongly flat. Success is a proof for all such F, or one explicit triple (R, S, F) meeting all three hypotheses with F not S-strongly flat.

An argument valid only for countably presented F is insufficient: the source's motivation says the hard step is descending to countably presented modules, where the countable case already applies. Checking F/sF for one chosen s rather than every s in S also fails the hypothesis.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://saspublishers.com/article/25195/download/'
PDF_SHA256 = 'de60d0c14dfca3116485af668175ca56b3b7e50fc66f5ded5dca2bf7bcc89f65'
EVIDENCE = [(14, 'This is the Optimistic Conjecture of Positselski'), (14, 'presented modules, where the countable case applies')]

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
