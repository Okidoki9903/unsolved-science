"""New result and some open problems on the primitive degree of nonnegative tensors

Reported from [13]: the bound (n−1)^2+1 and its tightness (Theorem 1.10). Proved in this paper, per the abstract: the exponent set {1, …, (n−1)^2+1} for order m ≥ 3. Open: a description of all tensors attaining the bound (Question 4.1). The paper also poses Questions 4.2, 4.11, 4.12 and Conjecture 4.5, which this record does not cover.

Following Question 4.1 (page 10): for a nonnegative primitive tensor A of order m and dimension n, where γ(A) is the least r with M(A^r) > 0 in the notation of page 3, give a necessary and sufficient condition for γ(A) = (n−1)^2+1. Success is a proved two-way characterization of the whole extremal class for all admissible m and n. Re-proving the bound or exhibiting one extremal tensor does not count.

The answer 'exactly the tensors ≅ A0' is rejected. PDF page 10 records a tensor A_{n^2−3n+2}, marked there as not ≅ A0 (the relation symbol is garbled in the excerpt), with γ(A_{n^2−3n+2}) = γ(A0) = (n−1)^2+1 by Proposition 2.9 and Theorem 3.3, so a valid characterization must cover both.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1408.3457'
PDF_SHA256 = '13bc4f4642f5d5c566aa03f0a3027d024a86551c9817b4d5d0d8b3f65788646b'
EVIDENCE = [(10, 'can we give a characterization of such A'), (3, 'and the upper bound is')]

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
