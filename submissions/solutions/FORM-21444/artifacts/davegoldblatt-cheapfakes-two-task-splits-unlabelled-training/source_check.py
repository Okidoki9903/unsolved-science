"""ACM Multimedia Grand Challenge on Detecting Cheapfakes

The paper establishes the dataset fields, split sizes and label definition. The excerpt reports no solution or score, and gives Task 2 only as a row in Table 1.

For Task 1, given an image with caption1 and caption2, predict the label 1 (out-of-context) or 0 (not out-of-context). Table 1 gives the Task 1 public test split as 1000 images and 2000 captions with context annotation, and marks the training (161752 images, 360749 captions) and validation (41006 images, 90036 captions) splits as having no context annotation. Submissions are evaluated by the organizers on hidden test splits that are not made public, per page 3.

A result on the Task 1 public test split is not a result on Task 2. Table 1 lists the Task 2 public test split as 100 images with 100 captions, one caption per image, whereas the page-3 label field is defined over two captions for one image, matching Task 1's 2000 captions for 1000 images. The excerpt does not define Task 2 beyond that table row.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2207.14534'
PDF_SHA256 = 'd277a0662c3e910da2d160df062cecdee5342610edfaa6cff8fed1d438067def'
EVIDENCE = [(3, 'create the hidden test splits, which are not made publicly'), (3, 'Class label indicating whether the two captions are')]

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
