"""Driving with InternVL: Oustanding Champion in the Track on Driving with Language of the Autonomous Grand Challenge at CVPR 2024

The authors establish leaderboard numbers for three fine-tuned variants and state, without a figure, that an ensemble of v1 and v2 scores higher. The temporal failure is reported but not diagnosed beyond data format issues.

Scope the card to the one item the authors leave unresolved in Section 4: the temporal version InternVL4Drive-T 'had errors due to data format issues and achieved a lower score, which requires further exploration'. A resolution evaluates a temporal-input variant of the fine-tuned InternVL-1.5 model, free of those data format errors, with the metrics of Table 2 and compares it with the reported rows: InternVL4Drive-T (Accuracy 0.2080, Final Score 0.4600), InternVL4Drive-v2 (Accuracy 0.7339, Final Score 0.6002) and InternVL4Drive-v1 (Accuracy 0.7718, Final Score 0.5862, trained on about 10% of the training set). The authors state no target; 0.6002 is the reference value of their best single model, not a threshold they set.

InternVL4Drive-T exceeds v1 on the ChatGPT metric (61.1232 against 59.9800) yet has Final Score 0.4600 against 0.5862, with Accuracy 0.2080 and lower values in every other column of Table 2, so a claim based on one component metric is rejected. Reproducing 0.6002 with InternVL4Drive-v2 is a replication, not an answer to the temporal question.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2412.07247'
PDF_SHA256 = '0cc18030753be7ba40b604895b654f7386273710aba11fb174709967904fcc35'
EVIDENCE = [(3, 'due to data format issues and achieved a lower score'), (3, 'achieves a final score of 0.6002')]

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
