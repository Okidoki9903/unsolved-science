"""Pole solutions in the case of problems of flame front propagation and Saffman-Teylor "finger" formation without surface tension: open problems and possible ways of their solutions

The author asserts that a permanent source of remote poles is needed and reports the flame-front answer from the thesis [7]. Which source applies in channel Laplacian growth is left open; the excerpt is physical discussion, not a theorem.

For Laplacian growth in a channel without surface tension (Saffman–Taylor finger formation) described by pole dynamics, determine which permanent source of new remote poles is appropriate for matching the results obtained with surface tension: external noise, or an initial condition with infinitely many poles (PDF page 1). Success is an argument or computation specific to the channel problem showing either that an infinite-pole initial condition suffices or that noise is required.

In the flame-front case the source reports that noise is necessary to explain the increase of front velocity with system size, and that infinitely many initial poles cannot produce it. Carrying that verdict over to the channel without a separate argument is insufficient, since the paper says the channel situation is not known.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/nlin/0306038'
PDF_SHA256 = '98200dbe3fd18ac55527b940bd37de0f47965c5722b18b464e50324f9d6b600c'
EVIDENCE = [(1, 'it is a open question yet'), (1, 'what is situation in the channel Laplacian growth')]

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
