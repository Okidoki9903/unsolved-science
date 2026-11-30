"""WSSS4LUAD: Grand Challenge on Weakly-supervised Tissue Semantic Segmentation for Lung Adenocarcinoma

Challenge description. The excerpt establishes the training-set composition and how patch labels were produced (confidence-stratified pseudo labels verified by at least two pathologists, conflicts sent to a review board), with no results or evaluation metric shown.

Per Dataset Details, Section D (PDF p. 6): training patches at 10× magnification are cropped from 49 GDPH and 14 TCGA whole-slide images, each with a three-digit classification label [Tumor, Stroma, Normal]. Task: using only these patch-level labels as supervision, output a per-pixel assignment to tumor, stroma or normal tissue. Success is measured against the challenge's pixel-level annotations; their construction and the metric are cut off in this excerpt and must be taken from the full paper.

A classifier that reproduces every patch's three-digit label perfectly still fails: for a patch whose label flags more than one tissue type it gives no pixel map separating them. Training on pixel masks for the training patches is also out of scope, since those patches carry only the classification label.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2204.06455'
PDF_SHA256 = '3cc7e87f3b53f2724c4f34b417d890af2976896404189477d284fe183c3f7a89'
EVIDENCE = [(6, 'three digit classification labels, [Tumor, Stroma, Normal]'), (6, '49 WSIs from GDPH and 14 WSIs from TCGA')]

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
