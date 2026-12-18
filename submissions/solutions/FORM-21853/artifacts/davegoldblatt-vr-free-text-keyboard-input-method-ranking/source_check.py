"""Towards Low-burden Responses to Open Questions in VR

Establishes empirically, for this study's setup, that controller-based typing was the most suitable of three methods on a shared virtual keyboard (an effect of Cohen's d=0.61 is reported, but the excerpt truncates which comparison it belongs to). It does not establish an optimum across other keyboards or non-typing response modalities; that comparison is planned, not done.

Scope the entry to the paper's research question (PDF page 2): which existing virtual-keyboard input method is most suitable for free-text responses to open questions in VR user studies. Inputs are the three methods of Figure 1 (controller drumming, freehand, pinch), all operating on the same adjustable virtual keyboard. Success for a replication is a within-VR usability comparison that reproduces or contradicts the reported ranking with controller-based typing on top. The separate open task is the planned comparison of response modalities mentioned on PDF page 2, for which the excerpt gives no results.

A comparison in which the input methods run on different virtual keyboards (different key size or keyboard geometry) does not test the claim, because in the study all three methods operated on the same virtual keyboard (23×60 cm, hexagonal keys of 8 cm diameter, participant-chosen QWERTY or QWERTZ layout), so that differences are attributable to the input method. Showing that a physical keyboard outside VR is faster is also insufficient: the paper already states that typing in VR is slower than out-of-VR typing, and leaving VR reintroduces the break in presence the work aims to avoid.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2104.12020'
PDF_SHA256 = '02a42c6e001ac707274bdfef3d58408a0057b0adb865142a202a2252cc26c3c8'
EVIDENCE = [(3, 'based typing is the most suitable text-entry method'), (2, 'were operating on the same virtual keyboard')]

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
