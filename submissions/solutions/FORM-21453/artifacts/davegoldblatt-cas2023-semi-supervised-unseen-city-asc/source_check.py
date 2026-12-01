"""Description on IEEE ICME 2024 Grand Challenge: Semi-supervised Acoustic Scene Classification under Domain Shift

The authors establish a dataset, a challenge protocol and a pseudo-label SE-Trans baseline at 59%. Their explanation of the low Public square accuracy is stated as an assumption, not a tested finding.

Using the CAS 2023 development set described on page 2 (4.8 hours labeled, 19.3 hours unlabeled, 10 scene classes), train a scene classifier and score it on the evaluation set drawn from 12 cities, 5 of them unseen. Success is a macro-average accuracy above the 59% baseline of Section 3.5, with per-scene accuracies reported as in Table 2.

A system validated only on held-out recordings from development cities does not count, because the evaluation set includes 5 unseen cities specifically to test domain shift. A gain shown only for Metro (already 90%) while Public square stays at 29% must still be judged by the macro-average.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2402.02694'
PDF_SHA256 = 'ed0d553f49f978cb06f395aa25a87db7bc973a5e764360c40990f8d2006c1f74'
EVIDENCE = [(4, 'macro-average accuracy score of 59% on the evaluation'), (3, 'data are selected from 12 cities, with 5 unseen')]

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
