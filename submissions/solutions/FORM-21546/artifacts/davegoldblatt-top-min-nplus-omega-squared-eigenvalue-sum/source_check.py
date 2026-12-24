"""Unsolved Problems in Spectral Graph Theory

Confirmed per the survey: weakly perfect graphs, Kneser graphs, Johnson graphs and two classes of strongly regular graphs (Elphick, Linz and Wocjan). The ω = 2 case follows from the reported Lin–Ning–Wu confirmation of Conjecture 3 for ω = 2. The general conjecture is presented as open. The C7 remark shows only that taking ℓ = n+(G) alone fails.

Let G be a graph with m edges, clique number ω(G), adjacency eigenvalues λ1 ≥ λ2 ≥ …, and n+(G) positive eigenvalues counted with multiplicity. Following Conjecture 4 (PDF p.4), prove or refute that the sum of λi² over i = 1,…,ℓ is at most 2(1 − 1/ω(G))m, where ℓ = min{n+(G), ω(G)}. Success is either a proof for all graphs, or one explicit graph, with its spectrum and clique number computed, that violates the inequality at exactly this ℓ. Proofs for further special families are partial progress only.

Graphs with ω(G) = 2 cannot be counterexamples. For them ℓ ≤ 2 and the right side is m, and the survey reports that Conjecture 3 (λ1² + λ2² ≤ 2(1 − 1/ω)m) was confirmed for ω = 2 by Lin, Ning and Wu, which bounds the ℓ-term sum. Weakly perfect graphs, Kneser graphs, Johnson graphs and the two listed classes of strongly regular graphs are also confirmed. The paper's C7 example (n+(C7) = 3) refutes only the variant with ℓ = n+(G). C7 is triangle-free, so under the min with ω it is not a counterexample to Conjecture 4.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2305.10290'
PDF_SHA256 = '6dfa0b6de8361668e3498cd178cf8aa20c14847f1ab38b1e45ca5cafe00b0b3b'
EVIDENCE = [(4, 'would result in a counterexample to Conjecture 4'), (4, 'weakly perfect graphs, Kneser graphs, Johnson graphs and two classes')]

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
