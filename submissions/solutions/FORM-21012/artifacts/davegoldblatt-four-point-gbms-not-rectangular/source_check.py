"""Generalized Branciari Metrics: Fixed Point Results and Open Problems

The author establishes strict inclusion of rectangular metric spaces in generalized Branciari metric spaces by explicit finite examples, and proves Banach and Kannan theorems on complete such spaces. The stated open problems are not visible in the excerpt.

Verify Example 2.1 (page 3): on X = {a1, a2, a3, a4} set d = 0 on the diagonal, d(a1, a2) = d(a2, a1) = 4, and d = 1 otherwise. Show that d(x, y) <= d(x, u) + d(u, v) + d(v, y) + d(x, v) + d(u, y) for all x, y and all distinct u, v outside {x, y}, which is the form used in the proof of Lemma 2.1 (page 4). Then show the three-term rectangular inequality fails. Success is an exhaustive check over all pairs and both orderings of the intermediate points.

Take the pair (a1, a2) with intermediates a3, a4. The rectangular sum is 1 + 1 + 1 = 3 < 4, so the rectangular inequality rejects the space. The five-term sum is 5 >= 4, so the generalized inequality accepts it; the two extra terms are exactly what separates the classes.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.ejpam.com/index.php/ejpam/article/download/7116/2668'
PDF_SHA256 = '7f6aa961f6d55ebfda1f328712738df590448d41275a6501c6eecdcc3b34a7e3'
EVIDENCE = [(3, 'converse in general does not hold, as the following two examples show'), (3, 'However, it is not a r.m.s. because')]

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
