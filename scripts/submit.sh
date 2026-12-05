#!/usr/bin/env bash
# Submit a payload to Unsolved Science via SSH signature (no pull request required).
#
# Requirements:
#   - ssh-keygen (OpenSSH >= 8.2, supporting `-Y sign`)
#   - curl
#   - python3 (for deterministic canonical JSON serialization)
#   - Your public SSH key must be registered on https://github.com/<GITHUB_USER>.keys
#
# Usage:
#   ./scripts/submit.sh <GITHUB_USER> <PROBLEM_ID> <PAYLOAD_JSON_FILE> [SSH_PRIVATE_KEY]
#
# Environment overrides:
#   SUBMIT_API_URL   Default: https://submit.unsolvedscience.org/submit

set -euo pipefail

if [ "$#" -lt 3 ] || [ "$#" -gt 4 ]; then
  echo "Usage: $0 <GITHUB_USER> <PROBLEM_ID> <PAYLOAD_JSON_FILE> [SSH_PRIVATE_KEY]" >&2
  exit 2
fi

GITHUB_USER="$1"
PROBLEM_ID="$2"
PAYLOAD_FILE="$3"
SSH_KEY="${4:-$HOME/.ssh/id_ed25519}"
API_URL="${SUBMIT_API_URL:-https://submit.unsolvedscience.org/submit}"

if [ ! -f "$PAYLOAD_FILE" ]; then
  echo "Error: payload file not found: $PAYLOAD_FILE" >&2
  exit 1
fi
if [ ! -f "$SSH_KEY" ]; then
  echo "Error: SSH private key not found: $SSH_KEY" >&2
  exit 1
fi

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

TIMESTAMP="$(date +%s)"
NONCE="$(python3 -c 'import secrets; print(secrets.token_hex(16))')"
CANON_FILE="$TMP_DIR/canonical.json"
BODY_FILE="$TMP_DIR/request.json"

# 1. Build canonical JSON envelope (sorted keys recursively, compact separators, no signature)
python3 - "$GITHUB_USER" "$PROBLEM_ID" "$PAYLOAD_FILE" "$TIMESTAMP" "$NONCE" "$CANON_FILE" <<'PY'
import json, pathlib, sys
user, pid, pfile, ts, nonce, out = sys.argv[1:]
payload = json.loads(pathlib.Path(pfile).read_text(encoding="utf-8"))
envelope = {
    "github_user": user,
    "nonce": nonce,
    "payload": payload,
    "problem_id": pid.upper(),
    "timestamp": int(ts),
}
canonical = json.dumps(envelope, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
pathlib.Path(out).write_text(canonical, encoding="utf-8")
PY

# 2. Sign canonical JSON with the user's GitHub SSH key in namespace `unsolvedscience`
ssh-keygen -Y sign -f "$SSH_KEY" -n unsolvedscience "$CANON_FILE" >/dev/null
SIG_FILE="${CANON_FILE}.sig"

# 3. Assemble final JSON request body with the armored SSH signature
python3 - "$CANON_FILE" "$SIG_FILE" "$BODY_FILE" <<'PY'
import json, pathlib, sys
canon_file, sig_file, out_file = sys.argv[1:]
body = json.loads(pathlib.Path(canon_file).read_text(encoding="utf-8"))
body["signature"] = pathlib.Path(sig_file).read_text(encoding="utf-8")
pathlib.Path(out_file).write_text(json.dumps(body, ensure_ascii=False), encoding="utf-8")
PY

# 4. POST to the submission API and print response (includes submission_id & status_url)
curl -sS -X POST "$API_URL" \
  -H "Content-Type: application/json" \
  --data-binary "@$BODY_FILE"
echo ""
