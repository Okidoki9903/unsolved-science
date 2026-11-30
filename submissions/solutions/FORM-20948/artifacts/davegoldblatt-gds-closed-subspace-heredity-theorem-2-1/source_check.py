"""A closed subspace of a Gateaux differentiability space is a Gateaux differentiability space : over 46 years of open problem solved

The author claims a proof of Theorem 2.1 (Problem 1.8) and Corollary 2.6. The excerpt gives no resolution of Problem 1.7 or Problem 1.6, and the proof itself is not shown beyond the first lemmas.

Reproduce and check Theorem 2.1 (page 3). Let X be a Banach space on which every continuous convex function is Gateaux differentiable on a dense subset, and let M be a closed subspace of X. Show that every continuous convex function on M is Gateaux differentiable on a dense subset of M. Success is a complete, checkable argument covering the weak* slice Lemmas 2.2 and 2.3 and the final step on page 25 that passes from a hyperplane of M to M.

A submission that claims to answer Problem 1.7 from this theorem fails. Corollary 2.6 starts from X weak Asplund yet concludes only that M is a Gateaux differentiability space, which is the weaker property, so the weak Asplund subspace question is not answered by it.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2606.08192'
PDF_SHA256 = 'f595d87449db8555ca5e9917787852b5e825257a7abc48d20b574c1db40da308'
EVIDENCE = [(3, 'Suppose that M is a closed subspace of a'), (3, 'Must M be a weak Asplund space')]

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
