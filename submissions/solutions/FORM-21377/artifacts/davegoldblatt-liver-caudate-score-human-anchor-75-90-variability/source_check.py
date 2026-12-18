"""3D Segmentation in the Clinic: A Grand Challenge

The paper defines the competition data and scoring system. The reading of 75/90 as comparable to human performance is explicitly a rough indication: the authors say human scores vary across cases and across humans, and that they have not investigated this in detail for the competition data sets.

Per the scoring system (PDF pp. 6-7), an independent human observer's reference error values (Table 1) yield scores of 75 for liver CT and 90 for caudate MRI. Scoped task: obtain segmentations of the test cases from several independent observers, compute per-case scores under the same scoring system, and report the spread across cases and observers. Success is a per-case human score distribution that shows whether 75/90 is a defensible human-parity threshold.

Declaring an algorithm worse than a human because it scores below 75 on one difficult liver case is rejected, since the authors state such a score may still be very good. The liver reference also comes from one medical student with no previous liver-segmentation experience on ten test sets, so it is neither an expert level nor a per-case bound.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2611.10728'
PDF_SHA256 = '7f422bc3f811aa835ab64a2e5eef358074a3f98a01a8183646e56947aa81de2a'
EVIDENCE = [(7, 'We have not investigated this in detail'), (7, 'by a medical student with no previous')]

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
