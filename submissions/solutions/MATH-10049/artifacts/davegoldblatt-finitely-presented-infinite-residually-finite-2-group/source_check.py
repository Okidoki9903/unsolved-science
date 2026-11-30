"""Is every finitely presented periodic group finite?

The preprint claims residual finiteness of St_12(R) and the 2-group property of its finite-index subgroup G, and relies on companion paper [13] for infiniteness, finite presentation and periodicity. It states the element orders are unbounded, so a finitely presented infinite group of bounded exponent is not addressed. The excerpt shows no independent verification.

Restate the card as a status audit of Theorem 1.1 of 'An infinite finitely presented residually finite 2-group' (OpenAI, October 5, 2026). The task is to verify that G = ker(St_12(R) -> St_12(F_2)) is infinite, is a quotient of a finitely generated free group by the normal closure of finitely many words, is residually finite, and has every element of finite 2-power order. Success requires checking both this paper's residual-finiteness argument and the companion paper's construction of the infinite finitely presented periodic group St_12(R); the bounded-exponent case is recorded separately as untreated.

Grigorchuk's group is infinite, finitely generated, residually finite and a 2-group, yet it is not a witness, because the excerpt notes his theorem shows it is not finitely presented. A presentation that is finite only in a variety of groups or as a pro-2 group is rejected for the same reason: the card needs an ordinary finite presentation.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-infinite-finitely-presented-residually-finite-2-group-October-5-2026/residually-finite-torsion.pdf'
PDF_SHA256 = '756b9ed247d6d50a90e8d4e2bf138126847cecb25fdfa1147592863ca014de23'
EVIDENCE = [(1, 'infinite residually finite group with an ordinary finite presentation'), (1, 'establishes that this group is not finitely presented')]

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
