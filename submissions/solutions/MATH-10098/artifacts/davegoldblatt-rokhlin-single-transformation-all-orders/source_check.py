"""Rokhlin's multiple mixing problem – are all strongly mixing systems also strongly 3-mixing?

Claimed: all-orders mixing for a single invertible mixing transformation on an arbitrary probability space. Corollary 8.1 is stated to extend this to mixing endomorphisms and to mixing flows whose Koopman operators are strongly continuous on L1. Multi-generator actions are not covered, and the implication fails for Z^2 by Ledrappier's example. The excerpt shows no peer review or independent verification.

Record as a reported theorem: per Theorem 1.1, for an invertible mixing probability-preserving T, every k ≥ 3 and measurable A_1,…,A_k, the measure of A_1 ∩ T^(−n_1)A_2 ∩ … ∩ T^(−(n_1+…+n_(k−1)))A_k tends to the product of the μ(A_i) as the minimum gap tends to infinity. No standardness or countable-generation assumption is imposed. Order is counted by the number of sets, so the card's 3-mixing is k=3, which is multiplicity 2 in Rokhlin's convention. The reviewer task is to verify the theorem for a single time generator.

The case split is the number of time generators. For one transformation the preprint claims that mixing implies mixing of all finite orders. Per Corollary 8.1 the same holds for mixing endomorphisms and for mixing flows with strongly continuous Koopman operators on L1. For Z^2-actions it fails: Ledrappier's zero-entropy mixing Z^2 example is not threefold mixing. A card stated for general group actions would therefore be false, and the reported theorem must not be read as covering multi-generator actions.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/paper.pdf'
PDF_SHA256 = '45000cec6bcec95daede6af976803b7fc2ea995c5953cc2448ec48218db2b86d'
EVIDENCE = [(2, 'transformation is mixing of every finite order'), (2, 'distinction between one time generator and several is essential')]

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
