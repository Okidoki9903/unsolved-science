"""On an Open Question Concerning Product-Type Difference Equations

Proved by the author: Theorem 1 for b = a. The b = -a case is stated as analogous without a displayed theorem. Theorems 2-3 concern a scalar equation (6) that the excerpt does not display. Nothing in the excerpt is posed as remaining open.

Reproduce Theorem 1 (PDF page 5) for system (1), x_n = a/y_{n-p}, y_n = b*y_{n-p}/(x_{n-q}*y_{n-q}), with b = a nonzero real, nonzero real initial values, and the paper's even-p setting with p < q and p not dividing q. Success means proving three things: (i) if gcd(p,q) = 1, the subsequence x_{2pqn} tends to infinity and y_{2pqn} to zero exponentially, or vice versa; (ii) if gcd(p,q) > 1 and p/gcd(p,q) is odd, the solution is eventually periodic with period lcm(p,2q); (iii) if gcd(p,q) > 1 and p/gcd(p,q) is even, the behaviour is as in (i). Proving the analogue for b = -a, which the paper only asserts is similar, should be listed as a separate item.

The pair p = 4, q = 6 has gcd 2 and p/gcd = 2, which is even, so it falls under (iii) and must not be claimed periodic. The pair p = 6, q = 10 has p/gcd = 3, which is odd, so it falls under (ii) with period lcm(6,20) = 60. A formulation using only gcd(p,q) > 1 would wrongly merge the two.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1511.00359'
PDF_SHA256 = '186336e5ff6af2e34a382df64b24695744e1acc8ea5e347e6429e481a7a0e077'
EVIDENCE = [(5, 'is eventually periodic with period m, where m denotes'), (5, 'behaves in a similar fashion as in')]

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
