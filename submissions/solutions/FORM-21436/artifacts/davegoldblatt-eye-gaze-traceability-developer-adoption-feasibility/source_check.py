"""Grand Challenges of Traceability: The Next Ten Years

Page 20 explicitly poses developer adoption and eye-tracker feasibility as still open. The page-35 contributors state RQ1–RQ3 as questions they have addressed, but the excerpt shows no results. The two passages are separate parts of the volume, and the excerpt does not show that they share authors.

Open question, from page 20: how software developers can be persuaded to adopt new tools or processes for capturing such data, and whether it is feasible to ask developers to use an eye tracker. A contribution counts if it provides evidence on adoption or on the feasibility of eye-tracker use by developers. The page-35 questions (RQ1 whether eye gaze is a viable and feasible source for recovering links, RQ2 how a gaze-based algorithm compares with information retrieval methods, RQ3 how ground truth is determined) are listed by their authors as addressed with the iTrace environment and are not the open part.

A study showing that eye-gaze data yields useful candidate trace links does not answer the page-20 question. Page 20 already takes that value as given ('would undoubtedly generate great value for creating and maintaining trace links') and asks instead about developer adoption and whether developers can be asked to use an eye tracker.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1710.03129'
PDF_SHA256 = '2e98bc5e71ad4af275c4b746f057e0ed4045c2b1575b013012f9f92b5a12ffc5'
EVIDENCE = [(20, 'feasible to ask developers to use an eye tracker'), (35, 'RQ1: Is eye gaze a viable and feasible source to recover traceability links?')]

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
