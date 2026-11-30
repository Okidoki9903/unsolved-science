"""On Combinatorial Expansion of the Conformal Blocks Arising from AGT Conjecture

The authors prove Proposition 2.1 through Propositions 3.1–3.5 and list explicit basis coefficients only up to level 6. The excerpt states no open question, so this is a reproduction target, not an unsolved problem.

Reproduce Proposition 2.1 (p. 7): for the algebra Vir ⊗ H (Virasoro tensor Heisenberg), show there is a unique orthogonal basis of states |P⟩_λ⃗, indexed by pairs of Young diagrams, whose matrix elements of V_α, normalized by ⟨P'|V_α|P⟩ as in (2.14), equal Z_bif(α|P',μ⃗;P,λ⃗) of eq. (1.13) for all pairs μ⃗, λ⃗. Success requires existence, orthogonality and uniqueness of the basis at every level.

The explicit coefficients the authors computed for |λ⃗| ≤ 6 (p. 7) do not establish the claim. Inserting (2.11) into (2.14) gives an overdetermined system for the coefficients C_λ⃗^{μ1,μ2}(P), and solving it at levels 1–6 does not show it is solvable at higher levels; the authors call solvability 'rather non-trivial'. The Jack-polynomial case of Proposition 3.1 is also insufficient, since it covers only pairs of the form (λ,∅) and (μ,∅).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1012.1312'
PDF_SHA256 = '138ef27d7aa002d7e7bc72d75bd4c7f83dbfd7777518a37a33f81a98c4639b69'
EVIDENCE = [(7, 'There exists unique orthogonal basis'), (7, 'We found explicit form of the coefficients')]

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
