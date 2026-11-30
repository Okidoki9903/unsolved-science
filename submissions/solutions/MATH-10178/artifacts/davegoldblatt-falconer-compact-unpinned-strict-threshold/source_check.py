"""Falconer's conjecture

The preprint claims the unpinned, strict-inequality statement for compact sets in all d ≥ 2. Untreated in the excerpt: non-compact sets, the pinned version at threshold d/2, and the endpoint dim_H E = d/2. The excerpt shows no date and no peer review or independent consensus.

Attributed to the OpenAI preprint 'The Falconer distance conjecture in all dimensions' (Theorem 1.1; the excerpt shows no date). For every integer d ≥ 2 and every compact E ⊂ R^d with dim_H E > d/2, the distance set Δ(E) = {|x − y| : x, y ∈ E} has positive one-dimensional Lebesgue measure. No regularity beyond the dimension hypothesis is assumed: no Ahlfors regularity, no Fourier decay, and no requirement that Hausdorff and packing dimensions agree. Success means positive Lebesgue measure, not just full Hausdorff dimension of Δ(E). Left untreated in the excerpt: (a) sets that are not compact, since the theorem is stated only for compact E and the card's unrestricted 'sets' wording is not covered as written; (b) the pinned statement L^1(Δ_y(E)) > 0 for some y ∈ E at the threshold d/2; (c) anything at dim_H E = d/2.

Falconer's lattice-type examples of dimension exactly d/2 are why the threshold must be strict, so an endpoint statement is not what the theorem gives. A result showing only dim_H Δ(E) = 1 is insufficient, because the paper says Hausdorff dimension one alone would not suffice.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Falconer-distance-conjecture-in-all-dimensions-September-23-2026/paper.pdf'
PDF_SHA256 = '98a7e721547308b9cec673140ed1d86ecef44d73c56995b68a2c46fd8d4beb23'
EVIDENCE = [(2, 'The strict threshold is retained, and no endpoint assertion is made'), (3, 'no corresponding claim about a single pin is asserted')]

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
