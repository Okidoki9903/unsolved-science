"""Creative Captioning: An AI Grand Challenge Based on the Dixit Board Game

The authors propose the challenge and write down the decoy objective. The excerpt reports no agent, dataset or benchmark result for it.

Scope the card to Eq. (5), page 5: in a round where the agent is not the storyteller, given its hand H and the round's phrase X_target, choose the card C_decoy in H that maximizes the expected number of other players voting for it. Success is measured by votes received from other players, each worth 1 point to the agent. Clues are text-only, per the challenge rules on page 3.

An agent scored only on voting for the card it believes is the storyteller's does not address Eq. (5). The paper treats decoy choice and voting as two somewhat separable goals, and decoy points come from other players' votes, not from the agent's own guess.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2010.00048'
PDF_SHA256 = '701a443d66659a7404d5089893bd44c8efccbdff9ebbac772c5556ad894abf59'
EVIDENCE = [(5, 'best lures other players into voting for it'), (5, 'receive 1 point for each player')]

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
