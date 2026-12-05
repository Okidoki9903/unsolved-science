/**
 * Deterministic canonical JSON serialization matching Python:
 *   json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
 */

const TEXT_ENCODER = new TextEncoder();

export function canonicalizeValue(value) {
  if (value === null || typeof value !== "object") {
    return value;
  }
  if (Array.isArray(value)) {
    return value.map(canonicalizeValue);
  }
  const sorted = {};
  for (const key of Object.keys(value).sort()) {
    if (value[key] !== undefined) {
      sorted[key] = canonicalizeValue(value[key]);
    }
  }
  return sorted;
}

export function canonicalJson(value) {
  return JSON.stringify(canonicalizeValue(value));
}

/**
 * Canonical JSON string of the submission envelope WITHOUT the `signature` field.
 * Signed by `ssh-keygen -Y sign -n unsolvedscience`.
 */
export function canonicalSigningPayload(envelope) {
  const { github_user, problem_id, payload, timestamp, nonce } = envelope;
  return canonicalJson({
    github_user,
    nonce,
    payload,
    problem_id,
    timestamp,
  });
}

export async function sha256Hex(input) {
  const bytes = typeof input === "string" ? TEXT_ENCODER.encode(input) : input;
  const digest = await crypto.subtle.digest("SHA-256", bytes);
  return [...new Uint8Array(digest)]
    .map((b) => b.toString(16).padStart(2, "0"))
    .join("");
}
