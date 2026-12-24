"""On Two Unsolved Problems Concerning Matching Covered Graphs

The authors state the conjecture and report that they found no cubic counterexample, while exhibiting a solid brick that is not odd-intercyclic. The excerpt proves nothing toward the conjecture.

Prove or refute Conjecture 1.15 (p. 17): every cubic brick with no nontrivial separating cut is odd-intercyclic, in the sense defined in Section 1 of the paper (the definition is outside the supplied excerpt). A cut C = ∂(X) is separating when both C-contractions are matching covered. A refutation must give one explicit cubic brick, show it fails odd-intercyclicity, and show solidity: by Proposition 1.5 (p. 8), each nontrivial cut C needs an edge e that lies in no perfect matching meeting C in exactly one edge.

The graph of Figure 5(c) is a solid brick that is not odd-intercyclic, yet it does not refute the conjecture: the authors say they found no cubic example, so it is evidently not cubic. A cubic graph obtained by splicing two smaller matching covered graphs is also rejected, because its splicing cut is a nontrivial separating cut (p. 8) and it is therefore not solid.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1705.09428'
PDF_SHA256 = '547cc1c5c98d3784ad39a1476fa402c1b372a6c18db06104e0f2b1bc7baaa1c9'
EVIDENCE = [(17, 'not been able to find a cubic solid brick'), (17, 'is a solid brick which is not odd-intercyclic')]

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
