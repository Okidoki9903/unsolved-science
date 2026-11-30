"""Grand Challenge On Detecting Cheapfakes

The authors define a competition, its data splits and its ranking protocol. The excerpt reports no detection results and proves nothing.

Build a detector for re-contextualized image-caption pairs from the public data of Table 1. Training (161752 images, 360749 captions) and validation (41006 images, 90036 captions) carry no context annotation; the public test split (1000 images, 2000 captions) does. Success is measured by the organizers on the hidden test split (1000 images, 2000 captions) using the two aggregate scores of Section 5, built from 5 and 3 metrics that the excerpt does not list.

A detector fitted to the context annotations of the 1000-image public test split and reported on that same split is insufficient: the hidden split is withheld and augmented with new samples, so only organizer-side scoring counts. A method that assumes context labels for training pairs is out of scope, since Table 1 marks those splits as unannotated.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2304.01328'
PDF_SHA256 = '8fb92cb21ff990aeca23f988e8010e970cc3c4d010f7c30d10b027f8741a85b4'
EVIDENCE = [(3, 'not made publicly available, and will be used by the challenge organizers to evaluate the submissions'), (3, 'evaluated and ranked according to two aggregate scores')]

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
