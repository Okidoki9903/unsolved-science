"""Existence of a non-sofic, discrete, countable group (solution in an anonymized paper published by...

The preprint claims Theorem 1.1 over F2 only. Non-soficity depends on the external Elek–Szabó theorem. The excerpt contains no construction or proof, says nothing about fields of odd characteristic or other approximation properties, and shows no peer review or independent verification.

Attribute to the OpenAI preprint dated October 4, 2026, Theorem 1.1. The theorem claims a finitely presented torsion-free group G with a finite two-dimensional classifying complex, and elements a, b, c in F2[G] with ab = 1, ac = 0 and c ≠ 0, so ba ≠ 1. Success for the card means checking those three identities in F2[G] for the stated presentation, then applying Elek–Szabó Corollary 4.7 to conclude G is not sofic. Since G is finitely presented, the card's 'discrete, countable' requirement is subsumed.

No free-by-amenable group can be the witness: Ara, O'Meara and Perera proved stable finiteness for group algebras of such groups over division rings, so F2[G] would be directly finite. Likewise, a candidate presented only in characteristic zero is rejected, since group algebras in characteristic zero are directly finite for every group.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Torsion-Free-Group-Algebra-That-Is-Not-Directly-Finite-October-4-2026/direct-finiteness.pdf'
PDF_SHA256 = '7950476863f21811aaccb99ab12f24f81741e5077ca290394d029063024aaee8'
EVIDENCE = [(1, 'implies that the group in Theorem 1.1 is not sofic'), (1, 'stable finiteness for group algebras of free-by-amenable groups')]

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
