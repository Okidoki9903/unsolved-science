"""Short survey of results and open problems for parking problems on random trees

The survey restates exact enumerations and star/chain bounds already proved by Lackner and Panholzer (2016). It establishes nothing new in the excerpted pages, and no specific open problem is legible there.

Reproduce Theorem 3.2 and Corollary 3.4 (PDF page 8), results of Lackner and Panholzer (2016) quoted by the survey. For n >= 1 let F_n be the number of pairs (T, s) with T a rooted labelled (Cayley) tree of size n and s in [n]^n a parking function for T, and let M_n be the analogous count over mappings from [n] to [n]. Show M_n = n*F_n and F_n = ((n-1)!)^2 * sum_{j=0}^{n-1} (n-j)(2n)^j / j!. Success is a proof valid for every n, plus agreement with brute-force enumeration for small n, including n = 3.

Theorem 2.6 (PDF page 7) only bounds the per-tree count S(T, m) between the star and chain values, so F_n is a sum over trees and may not be computed as (number of trees) times one tree's count. The case n = 2 cannot test this: star_2 and chain_2 are the same tree (node 1 attached to root 2), and the formula gives 2 + 4, so F_2 = 6 and M_2 = 12. The case n = 3 does: F_3 = (2!)^2 * (3 + 12 + 18) = 132 and M_3 = 396, and 132 is not a multiple of the 9 rooted labelled trees on 3 nodes, so any uniform per-tree argument must be rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2505.15826'
PDF_SHA256 = '103d5ecbafc1fab832c0618af23f0d073a710723da3c0d3a9917dde04eef07bb'
EVIDENCE = [(8, 'tree parking functions is for n ≥ 1 given as follows'), (7, 'labelled tree T of size n it holds')]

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
