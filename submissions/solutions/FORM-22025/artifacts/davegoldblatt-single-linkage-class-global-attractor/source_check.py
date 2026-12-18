"""A Proof of the Global Attractor Conjecture in the Single Linkage Class Case

Proved: persistence under Theorem 4.10's hypotheses and the Global Attractor Conjecture for one linkage class (including weakly reversible, deficiency zero, single linkage class). The excerpt establishes nothing for networks with several linkage classes.

Reproduce Corollary 4.11 (p.20): for a complex-balanced mass-action system {S,C,R,K} with exactly one linkage class, show that any complex-balanced equilibrium in the interior of a positive compatibility class is a global attractor of the interior of that class. The route is Theorem 4.10 (p.19): for a weakly reversible single-linkage-class network, a bounded trajectory whose ω-limit set lies entirely in the boundary or entirely in the interior has ω-limit set disjoint from the boundary. Success requires both of Theorem 4.10's trajectory conditions to be verified, which the paper takes from its reference [13] for complex-balanced systems.

The network (3.5) of Example 3.2 (p.10) is displayed as three separate connected reaction chains, so it has three linkage classes and Corollary 4.11 does not apply to it as stated. A formulation that claimed attraction for that network from this result alone would overreach the single-linkage-class hypothesis.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1101.0761'
PDF_SHA256 = 'bdac6c18d5cce43a67758b846f08a63d86b46f83a0abd5efd5fc9baeca2596ef'
EVIDENCE = [(20, 'any complex-balanced equilibrium contained in the interior of a'), (19, 'single linkage class chemical reaction network with mass-action kinetics')]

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
