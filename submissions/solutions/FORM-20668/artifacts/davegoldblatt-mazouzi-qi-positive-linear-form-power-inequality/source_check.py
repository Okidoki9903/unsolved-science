"""On an Open Problem by Feng Qi Regarding an Integral Inequality

The authors prove a sufficient condition (Theorem 1, Corollaries 1–3) that answers Qi's problem positively. The excerpt does not claim the condition is necessary and states no remaining open question.

Recast as a reproduction of Theorem 1 (PDF page 3). Let L be a linear space of real-valued functions, G a positive linear form on L, p ≥ q ≥ 1, and f, g positive functions in L with G(g) > 0 and fg, gf^p in L. Assuming [G(g)]^(p−1) ≤ [G(gf)]^(p−q), prove [G(gf)]^q ≤ G(gf^p). Success is a derivation from the Jensen-type Lemma 1 (PDF page 4) applied to the normalized form F = G/G(g).

Hypothesis (3) cannot be dropped. Take Lebesgue integration on [0,1], g ≡ 1, f ≡ 1/2, p = 2, q = 1: then G(gf) = 1/2 exceeds G(gf²) = 1/4, so (4) fails, and (3) fails too since 1 > 1/2.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://vuir.vu.edu.au/17800/1/mazineq-qi.pdf'
PDF_SHA256 = 'b6a3bc9e365c555baec2bf28d8917466eb800457296b2c109a0fe08688dc58e4'
EVIDENCE = [(3, 'G is a positive linear form on L such that'), (4, 'a form of the classical Jensen inequality')]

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
