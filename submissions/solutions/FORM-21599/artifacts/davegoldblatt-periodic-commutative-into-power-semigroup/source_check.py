"""The Lyapin's notebook: a collection of unsolved problems in Semigroup Theory

Established (cited to [3]): embeddability holds for all regular commutative semigroups and for some finite non-regular commutative ones. Open in the source: whether it holds for every periodic commutative semigroup.

Input: a periodic commutative semigroup S. Decide Problem 5.3 (PDF page 14): does there always exist a periodic Abelian group G and an injective homomorphism from S into the power semigroup over G, in the sense of the paper's Section 5? Success is a construction of G and the embedding valid for every such S, or one explicit periodic commutative semigroup (necessarily non-regular, given the cited result) with a proof that no periodic Abelian G admits such an embedding.

A regular commutative semigroup cannot serve as a counterexample, because the paper states the answer is yes for all of them. Dropping the hypotheses on S is also excluded, since the paper notes that not every semigroup embeds in the power semigroup over a periodic group. The open content is therefore the periodic, commutative, non-regular case.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2604.04763'
PDF_SHA256 = '0516c76e8a6e2d0e0f2985645a353160b2e97f30f5339aaa52159b930b4b3562'
EVIDENCE = [(14, 'Is every periodic commutative semigroup'), (14, 'not every semigroup can be embedded into the power semigroup')]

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
