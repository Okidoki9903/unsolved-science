"""Does the partition principle (PP) imply the axiom of choice (AC)?

Claimed: the unprovability of AC from ZF + PP (relative to Con(ZF)), with AC_WO holding in the model. Consequences for the dual Cantor–Schröder–Bernstein principle and the Weak Partition Principle are deferred to Remark 7.3, which is not in the excerpt.

Restate the card as follows. Over ZF (with Foundation and full Separation and Replacement), is PP → AC provable? Status: claimed no, via relative consistency in Theorem 1.1 (preprint, Sept 24, 2026, unrefereed). Success criterion for the claimed result: a single model of ZF in which full PP holds, and in which some family of nonempty sets has no choice function. The preprint also asserts AC_WO in that model.

A model of ZF + AC_WO + SVC⁺(A) where only reverse injections for surjective images of A hold is insufficient: Ryan-Smith shows that such local principles need not imply full PP. The model must therefore verify PP for all sets.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Partition-Principle-does-not-imply-Choice-September-24-2026/partition-principle-without-choice.pdf'
PDF_SHA256 = '7101fb4828d8d2ba26e000ee813f467bc38fb974f00ed38d8da37926e4386005'
EVIDENCE = [(3, 'gives a negative answer to the Partition Principle versus Choice problem'), (4, 'they need not imply full PP')]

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
