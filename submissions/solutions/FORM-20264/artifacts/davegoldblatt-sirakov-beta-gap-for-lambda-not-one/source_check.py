"""On Sirakov's open problem and related topics

Established: existence outside [min β_i(λ), max β_i(λ)] (Theorem A), nonexistence on a partial region for λ>1 (Theorem 1.5), non-attainment of A at β=min β_i(λ) plus asymptotics (Theorem 1.6). Open: the full β-range when λ≠1.

Consider the system −Δu+u=μ1u³+βuv², −Δv+λv=μ2v³+βu²v on R^N (N≤3), with μ1, μ2>0 and λ>0, λ≠1. Let β1(λ) and β2(λ) be the thresholds of Theorem A, which gives positive solutions for β in (0, min{β1,β2}) ∪ (max{β1,β2}, ∞). Task (Sirakov's open problem, Sections 1.2–1.3): for λ≠1, determine the optimal β-range for existence, that is, prove existence or nonexistence of a positive solution for β in [min{β1(λ),β2(λ)}, max{β1(λ),β2(λ)}]. Success means a complete answer on this whole interval for every λ≠1. A partial result counts only if it settles (λ, β) values not already covered by Theorem 1.5 or Theorem 1.6, and it must be labeled partial.

Citing Theorem 1.6 (the least-energy level A is not attained at β=min{β1(λ),β2(λ)} when that value is below √(μ1μ2)) as proof that no positive solution exists there is insufficient. Non-attainment of the ground-state level does not rule out positive solutions at higher energy. Separately, the case λ=1 is excluded because it is already solved, with optimal range (0, min{μ1,μ2}) ∪ (max{μ1,μ2}, ∞).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://journals.sns.it/index.php/annaliscienze/article/download/5429/877'
PDF_SHA256 = '4f81d07d0976879fd9cbef4e2dc322e726e25f8ec985037a72280c0da6a7806a'
EVIDENCE = [(7, 'what is the optimal range for the existence'), (6, 'much less is known on whether there exists a solution')]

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
