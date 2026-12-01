"""MMSys'21 Grand Challenge on Detecting Cheapfakes

The paper establishes a baseline measurement and an evaluation protocol. It reports no participant results, and the hidden-split score formula (a function of accuracy, F1 and MCC) is left to the organizers.

Given an image and its associated captions, classify the sample as out-of-context or not, and report accuracy, precision, recall, F1 and Matthews correlation on the public test split (1000 images, 2000 captions, Table 1). A result counts as beating the reference only if it exceeds the Table 2 baseline (accuracy 0.82, F1 0.81, MCC 0.64) on that same split. Latency, trainable-parameter count and model size are reported separately, against 35 ms, 2.5 million and 10.2 MB.

Comparing a new model against the accuracy published in the original baseline paper is rejected. Page 5 notes that figure came from a slightly different dataset, so only the 0.82 public-test value is a like-for-like reference.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2107.05297'
PDF_SHA256 = '52addfad2690dfbc52f2390130b64593e9643d5021fee3f28fca0a9a059a7e95'
EVIDENCE = [(5, 'This model achieves 82% accuracy when run on the public'), (3, 'COSMOS dataset is augmented with new samples')]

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
