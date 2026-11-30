"""Summary On The ICASSP 2022 Multi-Channel Multi-Party Meeting Transcription Grand Challenge

The excerpt establishes the scoring rule and baseline DER values only. Participant results are not in the excerpt, so the baseline may already have been surpassed.

Scope the card to Track 1 as scored on page 2: build a speaker diarization system for the Eval-Ali-far and Test-Ali-far sets and report DER at collar sizes 0 and 0.25 s. Success is a DER at the 0.25 s collar below the Table 1 baseline (15.24% on Eval-Ali-far, 15.60% on Test-Ali-far), since ranking uses that collar. The card should be framed as reproducing or exceeding a published baseline, not as an unsolved problem.

A DER on Eval-Ali-far lying between 15.24 and 24.52 beats the baseline if scored at collar 0 but loses to it at collar 0.25 s. A claim that does not state the collar is therefore rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2202.03647'
PDF_SHA256 = '289d6b12f827a6dc5ff95b104988ddfb8f05658b9f3bca11975fb09bcda72446'
EVIDENCE = [(2, 'based on the 0.25 second collar size'), (2, 'Speaker diarization results on Eval and Test in DER')]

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
