"""Islands: from coding theory to enumerative combinatorics and to lattice theory - overview and open problems

Proved: the node bound for such trees, which the page then applies to rectangular islands ordered by inclusion. The excerpt contains none of the survey's open problems.

Reproduce Lemma 1 (page 5): let T be a finite rooted tree in which every non-leaf node has at least two sons, with ℓ leaves and node set V; prove |V| ≤ 2ℓ−1. The source argument orients edges away from the root and compares the in-degree sum |V|−1 with the out-degree sum, which is at least 2(|V|−ℓ). Success is a complete proof of the inequality under exactly this branching hypothesis.

A path on three nodes rooted at one end has ℓ = 1 and |V| = 3 > 2ℓ−1 = 1. It is excluded only because its non-leaf nodes have a single son, so a formulation that drops the two-sons hypothesis is false.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'http://mat76.mat.uni-miskolc.hu/mnotes/download_article/798.pdf'
PDF_SHA256 = 'd3d69c5220284d793818d61d9da79046ae2950fc7870f7e1c524b718369ee62f'
EVIDENCE = [(5, 'Let T be a rooted tree such that any non-leaf'), (5, 'all non-leaf nod has at least two sons')]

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
