"""Can an AI Win Ghana's National Science and Maths Quiz? An AI Grand Challenge for Education

The authors describe the quiz format with sample questions and pose the challenge. The excerpt contains no evaluated AI system or accuracy figure.

Build a system that plays Round 2 (Section 2.2) under the stated rules: questions are directed to all three teams simultaneously, a team answers by ringing its bell, and an answer must come within 10 seconds, or 30 seconds for questions that involve calculations. Score it by the stated rule: 3, 2 or 1 points for a correct answer on the first, second or third attempt, and -1 for a wrongly answered question. The paper's title asks whether an AI can win the quiz; the excerpt states no Round 2-specific success threshold and no held-out-question protocol, so the measure is the Round 2 point total under these rules.

For the paper's Round 2 example about the incorrect name 2-ethylpentane, the answer 3-methylhexane produced with unrestricted offline time does not count, because the time limit (10 seconds, or 30 seconds for calculation questions) is part of the round. Two systems with the same number of correct answers are not equivalent either: a correct answer is worth 3, 2 or 1 points depending on the attempt, and each wrong answer costs a point, so accuracy on attempted questions alone does not determine the Round 2 score.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2301.13089'
PDF_SHA256 = '5a33cc43aef73578b83dcb8e67a3d65ff9e4fa8b65ba649f41485110593a03c8'
EVIDENCE = [(3, '3 points on the first attempt'), (3, 'A wrongly answered question attracts a penalty of')]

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
