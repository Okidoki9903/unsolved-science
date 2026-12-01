"""ON SOME OPEN PROBLEMS OF MAHMOUDI AND RENSHAW

Proved: every cardinal is realized as the number of (P)-covers (Theorem 2.11) and of strongly flat covers (Theorem 2.13) of some cyclic act. The excerpt states no residual open question.

Reproduce Theorem 2.11 (page 4): given a cardinal α, exhibit a monoid S and a cyclic right S-act A (that is, S/ρ for a right congruence ρ on S) whose number of (P)-covers is exactly α, not merely at least α. The excerpt states the theorem but not its proof. The criteria it supplies immediately before the statement are Lemma 2.9 (for a right reversible submonoid P of S, the relation sρs′ ⇔ ps = qs′ for some p, q ∈ P is a right congruence and S/ρ satisfies condition (P)) and Lemma 2.10 (the map S/σ → S/ρ, sσ ↦ sρ, is a coessential epimorphism if and only if σ ⊆ ρ and uS ∩ [1]σ ≠ ∅ for all u ∈ [1]ρ). The convention for when two (P)-covers count as the same must be taken from the paper, since the excerpt does not state it.

The count depends on the act and on the size of the generating set. For S = X* with X a set of more than 3 elements (as printed in Corollary 2.5), the one-element act {Θ} has no (P)-cover, so the value α = 0 occurs there. By contrast, the proof of Theorem 2.3 shows via Lemma 2.2 that S/ρ has a (P)-cover when [1]ρ = {1} or when every element of [1]ρ is a power of a single generator. The generator hypothesis therefore cannot be dropped: over the free monoid on one generator the one-element act has [1]ρ = S commutative, hence right reversible, and Lemma 2.2 yields a (P)-cover.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://koreascience.or.kr/article/JAKO201423366169369.pdf'
PDF_SHA256 = 'ed3a912ed38799471267a19ff2d64a92ad102ca6228368e6548a36939e9d4bc4'
EVIDENCE = [(4, 'a monoid S and a cyclic S-act A whose number'), (3, 'Let X be a set with more than 3 elements')]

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
