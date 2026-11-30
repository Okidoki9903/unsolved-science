"""On an ERDÖS’S Open Problem

Proved in the excerpt: Lemma 1 (only the trivial barriers 1 and 2 for ε above a threshold; the symbol is illegible, but Lemma 3 forces it to be ε > 1), Lemma 2 (infinitely many non-barriers), Lemma 3 (nontrivial barriers for ε in (0,1]), the Corollary (number of barriers → ∞ as ε → 0), and Lemma 4 (a finite local test for ε in (0,1] and n ≤ p_1⋯p_{r+1}). Open: Erdős's question. Smarandache's finiteness conjecture rests on a density limit stated on p.2. Several symbols in the excerpt are illegible.

Let ν(n) be the number of distinct prime factors of n. For ε > 0, call n a barrier for εν if m + εν(m) ≤ n for every m < n. Answer Erdős's question (p.1): does some ε > 0 have infinitely many barriers? Success is either (a) an explicit ε > 0 together with a proof that it has infinitely many barriers, or (b) a proof that every ε > 0 has only finitely many barriers (Smarandache's conjecture). Within its stated range (ε in (0,1], n ≤ p_1⋯p_{r+1}), Lemma 4 may be used to reduce the barrier test to finitely many m just below n.

The quantifiers separate the two outcomes. An affirmative answer needs a single fixed ε > 0 with infinitely many barriers. The finiteness conjecture needs finiteness for every ε > 0. Two results in the paper settle neither. Lemma 3 gives at least one nontrivial barrier for each ε in (0,1]. The Corollary says the number of barriers grows without bound as ε → 0. Both are consistent with every fixed ε having only finitely many barriers.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://vixra.org/pdf/1404.0142v1.pdf'
PDF_SHA256 = '7142491619bb0dacb820d1c4fbfd5b02b0daa3db854784ba81c0ba8f3763a354'
EVIDENCE = [(1, 'Are there infinitely many barriers for'), (1, 'there are nontrivial barriers for')]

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
