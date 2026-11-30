"""On some open problems of number theory

Established, as reported: 65 known values, finiteness (Chowla), at most one exception and none below 14·10^60 (Weinberger). Open: whether that one exception exists.

Decide whether there is a convenient number d > 1848. By Gauss's characterization (Problem 5, p.3), these are the d with p(−4d) = 1, where p(D) counts the classes of positive primitive forms of discriminant D in the principal genus. Success means either exhibiting such a d with a proof that p(−4d) = 1, or proving that none exists. The survey records that Euler's 65 known values end at 1848, and that Weinberger proved at most one larger value exists, with none up to 14·10^60.

The question is strict: d must exceed 1848, and Euler's largest value 1848, itself convenient, does not count. The defining condition is p(−4d) = 1, meaning a single class in the principal genus of discriminant −4d, not a single class of discriminant −4d overall. A search or proof keyed to total class number one addresses a different question. Reproving Chowla's finiteness or Weinberger's at-most-one bound does not settle the problem, and neither does extending the exhaustive search beyond 14·10^60 without finding a value.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://doi.org/10.5486/pmd.2018.7983'
PDF_SHA256 = '9bd6452b360c54e788b3af75a82eb5efda29d89b7d94294075767aa23d0ca3f1'
EVIDENCE = [(3, 'Problem 5 (Euler 1778)'), (3, 'there is at most one greater than 1848')]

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
