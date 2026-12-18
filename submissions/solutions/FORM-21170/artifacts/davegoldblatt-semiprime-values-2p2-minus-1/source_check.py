"""Few possible infinite sets of triplets of primes related in a certain way and an open problem

The author gives only conjectures with numerical examples (the p list, and the (m, n) shifts for Conjectures 2–3). Nothing is proved. The final open problem about which q occur is cut off in the excerpt.

Prove or disprove that the set of primes p for which 2p^2 − 1 = q·r with q and r prime (q = r allowed, as in p = 5, 49 = 7·7) is infinite (Conjecture 1, p.1). Success is a proof of infinitude, or a proof that only finitely many exist. Finding more examples does not count.

p = 7 gives 2·49 − 1 = 97, which is prime and so not a product of two primes. This matches the paper's list (5, 19, 23, …), which skips 7. A formulation that allowed 2p^2 − 1 itself to be prime would therefore be a different problem.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://vixra.org/pdf/1406.0079v1.pdf'
PDF_SHA256 = 'ca772c40ffb4ceb4a527fb3ac6b9acf50256b6e8ef8d4af7b4915a64e3b8782b'
EVIDENCE = [(1, 'There exist an infinity of primes p such that'), (1, 'such primes are: 5, 19, 23, 29, 31')]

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
