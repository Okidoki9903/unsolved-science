"""On an open question regarding generalized number systems in Euclidean spaces

Theorem A is an established result of Michalek, quoted as background. The abstract says the authors raise an open question on Euclidean spaces with a partial answer, but neither appears in the excerpt.

Reproduce Theorem A (PDF page 1, journal p. 93) as a known result. Let M be an integer with t=|M| different from 0 and 1, A={a_0=0,a_1,…,a_{t−1}} a complete residue system modulo M, and B=A−A. Prove that every integer n equals c_0+c_1M+…+c_hM^h with all c_i in B, for some positive integer h that may depend on n, if and only if gcd(a_1,…,a_{t−1})=1. Success is a proof of both directions, not a claim about the Euclidean-space generalization.

Take M=3 and A={0,2,4}, a complete residue system modulo 3 with gcd 2. Then B={0,±2,±4}, every admissible sum is even, and n=1 has no representation for any h, so the criterion correctly rejects this A.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://ac.inf.elte.hu/Vol_052_2021/doi/093_52.pdf'
PDF_SHA256 = '7caa467e395077c863d82d0dfe16f133e227095dc271871cae39835e310c43a3'
EVIDENCE = [(1, 'Any integer n can be written in the'), (1, 'for some positive integer h if and only if')]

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
