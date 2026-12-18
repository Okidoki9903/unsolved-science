"""Open Problems on the Null Space and Image Space of the Adjacency Matrix

The authors establish Problems 1.1 and 1.2 for two constructed classes of core graphs, C1 and C2. Earlier cited results cover some graphs of diameter 2 and 3. The conjecture for all graphs is open.

Following Problem 1.2, for every simple graph G with at least one edge and adjacency matrix A, prove that the real row space of A contains a nonzero vector with all entries in {0,1} that is not equal to any row of A, or exhibit one graph for which no such vector exists. A counterexample must be certified by showing every nonzero (0,1)-vector in the row space is a row of A. Partial progress must name the graph class covered and must go beyond Theorems 2.3, 2.4, 3.7 and 3.18.

Exhibiting a row of A does not count: rows are (0,1)-vectors in the row space of any graph, so the claim would be trivial without the 'not a row' clause. An edgeless graph is excluded because its row space is zero. By Theorem 2.5, a counterexample search confined to non-core graphs cannot succeed.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2611.08244'
PDF_SHA256 = '678903d80fe40d918c42189fe253bb1b5298ae55509024884f6475e7d6eb9ddb'
EVIDENCE = [(2, 'Given any graph G with at least one edge'), (5, 'following necessary conditions for such graphs were')]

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
