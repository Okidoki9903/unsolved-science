"""The Atari Grand Challenge Dataset

The authors report an observed quality effect on their own dataset. The benefit of future professional-player data is their expectation, not a measured result in this excerpt.

Using the released human Atari 2600 replays, test how the final performance of a learner trained with the demonstrations depends on demonstration quality, which Section 7.1 ties to players who achieve higher scores. The excerpt asserts the effect ('As we have shown') but does not describe the learner or the experiment behind it, so those must be taken from the paper's earlier sections. Whether added professional-player data yields the improvement the authors predict is a separate question that the excerpt leaves untested.

Adding more replays from low-scoring players enlarges the dataset but is not the development Section 7.1 calls most important, which is more data from 'professional players' who achieve higher scores.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1705.10998'
PDF_SHA256 = '6a94527404fc8996d40d2441cfba3509bf6d19cd8e6196d5e952563e8ae9bbf3'
EVIDENCE = [(8, 'data quality affects the final performance dramatically'), (8, 'collect more data of “professional players” who achieve higher scores')]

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
