"""Grand Challenge of Quantum Applications

The authors argue a qualitative criterion with one illustrative example and prove nothing; the stated consequence is hedged ('might'). The excerpt names no application that satisfies the criterion. The abstract describes connecting advantage problems to real-world use cases as an essential, currently under-resourced challenge.

Following the page-10 discussion, take a proposed quantum-simulation use case and (a) name the larger technological process it belongs to, (b) identify that process's key bottleneck, and (c) show that the quantum-accelerated computation targets that bottleneck. Success is an explicit bottleneck argument. For a speedup not targeting the key bottleneck, the paper's hedged wording applies: it 'might prove useful without being truly transformative'.

A faster quantum method for generating candidate drug molecules does not target what the paper calls the primary bottleneck in drug discovery: assessing efficacy and toxicity within the complex environment of the human body, which it says is currently solvable only by expensive, high-attrition clinical trials.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2511.09124'
PDF_SHA256 = '9632f5a4c7825b3acb2d095f54b924af1c05d32f767b5b4b60dcecf32bd784ff'
EVIDENCE = [(10, 'a successful simulation must target the correct'), (10, 'not targeting the key bottleneck, therefore, might prove')]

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
