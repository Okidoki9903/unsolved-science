"""Free boundary minimal surfaces in the unit ball : recent advances and open questions

The survey establishes nothing here. It reports that uniqueness was asserted without proof in [85], restated as a conjecture in [25], and it poses the embedded case as open.

Following Open Question 5 (p. 16): let Sigma be an embedded free boundary minimal annulus in the Euclidean unit ball B^3. Decide whether Sigma must coincide with the critical catenoid after a rigid motion of B^3. Success is a proof of uniqueness for all embedded annuli, or an embedded free boundary minimal annulus not congruent to the critical catenoid.

A rotated copy of the critical catenoid is not a counterexample, because uniqueness is asserted only up to rigid motions. An immersed but non-embedded annulus would bear on the broader unproved claim of [85] about all annuli, but would not settle Question 5, which is restricted to embedded ones.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1907.05053'
PDF_SHA256 = '1fbb2614f25b481082e9416203716ceb0011b0afaaf4dd60b281210270ffb7d5'
EVIDENCE = [(16, 'Is the critical catenoid the only (up to rigid motions'), (16, 'it was claimed without proof that')]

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
