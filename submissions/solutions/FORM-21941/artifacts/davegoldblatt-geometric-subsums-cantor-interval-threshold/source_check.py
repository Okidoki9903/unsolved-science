"""Subsums of Null Sequences: A Survey and Open Questions

The dichotomy is established and covers geometric sequences only. General null sequences fall under the three-way classification of Theorem 3, and the survey's open questions are not in the supplied pages.

Reproduce Theorem 2 (p. 3) as a known result. For x_k=r^k and E(x) the set of all sums of ε_k x_k with ε_k in {0,1}, show that E(x) is a Cantor set for 0<r<1/2 and an interval for 1/2≤r<1. Take r>0, because the printed range starts at r=0, where the terms r^k with k≥1 all vanish and E(x)={0}. Success is a proof covering both regimes and the threshold case r=1/2.

The threshold separates two examples in the survey: r=1/2 gives E(x)=[0,1] by binary expansions (p. 1), while r=1/3 gives a set homeomorphic to the standard Cantor set (Theorem 1, p. 2). A statement that puts r=1/2 on the Cantor side is wrong.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2012.00813'
PDF_SHA256 = '46671cbf247280d6cc71db0e71ef08f82459adfb7a385d5d377aa0075be1cac8'
EVIDENCE = [(3, 'Theorem 2 ([1])'), (2, 'homeomorphic to the standard Cantor set')]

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
