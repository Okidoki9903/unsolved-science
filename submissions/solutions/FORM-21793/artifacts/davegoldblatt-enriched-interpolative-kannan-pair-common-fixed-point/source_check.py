"""On some open questions about multivalued enriched interpolative Kannan and Ćirić-Reich-Rus type contractions in a Banach space

The author proves existence of a common fixed point under uniform constants k, σ, A. The excerpt asserts no uniqueness for the pair and leaves no stated open problem.

Reproduce Theorem 3.1. Let X be a Banach space with d(x,y)=||x-y||, and let Φ,Ψ: X→BC(X) have compact values. Assume single constants k≥0, σ in [0,1), A in (0,1) such that H(kx+Φx, ky+Ψy) ≤ σ·D(x,Φx)^A·D(y,Ψy)^(1-A) for all x outside Fix(Φ) and all y outside Fix(Ψ), with H and D as in the paper. Success is a complete proof that the pair has a common fixed point (the paper's CFP), not a new open claim.

In Example 3.3, Φx={x,x+3} for x≥3, so every such x is a fixed point and D(x,Φx)=0. If the inequality were demanded for all x,y, it would force ky+Ψy to equal {(k+1)x,(k+1)x+3} for every x≥3, which is impossible since these sets differ; the restriction to non-fixed points is therefore scope-critical.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.math.ubbcluj.ro/~nodeacj/download.php?f=252-deb-23-0139-final-fin.pdf'
PDF_SHA256 = 'ca9526bea7d2ffbceb673e07358568c35b8bdea8bc812b77d88b3f786df05519'
EVIDENCE = [(8, 'be a pair of multivalued mappings such'), (8, 'Below we present an example to validate Theorem 3.1')]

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
