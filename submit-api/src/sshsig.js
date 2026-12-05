/**
 * Pure Web Crypto verifier for OpenSSH `SSHSIG` signatures
 * (`ssh-keygen -Y sign -n unsolvedscience`).
 *
 * Supports:
 *   - ssh-ed25519 (preferred)
 *   - ssh-rsa (rsa-sha2-512 / rsa-sha2-256, >= 2048-bit modulus)
 *
 * Works natively in Cloudflare Workers and Node.js 20+ with zero external deps.
 */

export const REQUIRED_NAMESPACE = "unsolvedscience";
const SSHSIG_MAGIC = new Uint8Array([0x53, 0x53, 0x48, 0x53, 0x49, 0x47]); // "SSHSIG"
const TEXT_ENCODER = new TextEncoder();
const TEXT_DECODER = new TextDecoder("utf-8", { fatal: true });
const MIN_RSA_MODULUS_BYTES = 256; // 2048 bits

function bytesEqual(a, b) {
  if (a.length !== b.length) return false;
  let diff = 0;
  for (let i = 0; i < a.length; i += 1) {
    diff |= a[i] ^ b[i];
  }
  return diff === 0;
}

function base64ToBytes(b64) {
  const clean = b64.replace(/\s+/g, "");
  if (!clean || clean.length % 4 === 1 || !/^[A-Za-z0-9+/]*={0,2}$/.test(clean)) {
    throw new Error("Invalid base64 encoding");
  }
  const binary = atob(clean);
  const out = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i += 1) {
    out[i] = binary.charCodeAt(i);
  }
  return out;
}

function bytesToBase64Url(bytes) {
  let binary = "";
  for (let i = 0; i < bytes.length; i += 1) {
    binary += String.fromCharCode(bytes[i]);
  }
  return btoa(binary).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/g, "");
}

function concatBytes(...chunks) {
  let total = 0;
  for (const c of chunks) total += c.length;
  const out = new Uint8Array(total);
  let offset = 0;
  for (const c of chunks) {
    out.set(c, offset);
    offset += c.length;
  }
  return out;
}

function encodeSshString(data) {
  const bytes = typeof data === "string" ? TEXT_ENCODER.encode(data) : data;
  const out = new Uint8Array(4 + bytes.length);
  const view = new DataView(out.buffer);
  view.setUint32(0, bytes.length, false);
  out.set(bytes, 4);
  return out;
}

class SshReader {
  constructor(bytes) {
    this.bytes = bytes;
    this.view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    this.offset = 0;
  }

  remaining() {
    return this.bytes.length - this.offset;
  }

  readRaw(n) {
    if (n < 0 || this.offset + n > this.bytes.length) {
      throw new Error("Unexpected end of SSH wire buffer");
    }
    const slice = this.bytes.subarray(this.offset, this.offset + n);
    this.offset += n;
    return slice;
  }

  readUint32() {
    if (this.offset + 4 > this.bytes.length) {
      throw new Error("Unexpected end of SSH uint32");
    }
    const val = this.view.getUint32(this.offset, false);
    this.offset += 4;
    return val;
  }

  readBytes() {
    const len = this.readUint32();
    return this.readRaw(len);
  }

  readString() {
    return TEXT_DECODER.decode(this.readBytes());
  }
}

/**
 * Parse an armored OpenSSH signature (`-----BEGIN SSH SIGNATURE----- ...`).
 */
export function parseSshSignature(armored) {
  if (typeof armored !== "string") {
    throw new Error("Signature must be a string");
  }
  const normalized = armored.replace(/\r\n/g, "\n").trim();
  const match = normalized.match(
    /^-----BEGIN SSH SIGNATURE-----\n([\s\S]+?)\n-----END SSH SIGNATURE-----$/
  );
  if (!match) {
    throw new Error("Malformed SSH SIGNATURE PEM armor");
  }
  const raw = base64ToBytes(match[1]);
  const reader = new SshReader(raw);

  const magic = reader.readRaw(6);
  if (!bytesEqual(magic, SSHSIG_MAGIC)) {
    throw new Error("Invalid SSHSIG magic header");
  }
  const version = reader.readUint32();
  if (version !== 1) {
    throw new Error(`Unsupported SSHSIG version: ${version}`);
  }
  const publicKeyBlob = reader.readBytes();
  const namespace = reader.readString();
  const reserved = reader.readBytes();
  const hashAlgorithm = reader.readString();
  const signatureBlob = reader.readBytes();
  if (reader.remaining() !== 0) {
    throw new Error("Trailing bytes in SSHSIG blob");
  }

  if (hashAlgorithm !== "sha512" && hashAlgorithm !== "sha256") {
    throw new Error(`Unsupported SSHSIG hash algorithm: ${hashAlgorithm}`);
  }

  const sigReader = new SshReader(signatureBlob);
  const sigAlg = sigReader.readString();
  const sigBytes = sigReader.readBytes();
  if (sigReader.remaining() !== 0) {
    throw new Error("Trailing bytes in SSH signature inner blob");
  }

  return {
    version,
    publicKeyBlob,
    namespace,
    reserved,
    hashAlgorithm,
    sigAlg,
    sigBytes,
  };
}

/**
 * Parse `https://github.com/<user>.keys` text into supported keys,
 * ordered with `ssh-ed25519` first and `ssh-rsa` second.
 */
export function parseGithubKeys(keysText) {
  if (typeof keysText !== "string") return [];
  const ed25519 = [];
  const rsa = [];
  for (const rawLine of keysText.split(/\r?\n/)) {
    const line = rawLine.trim();
    if (!line || line.startsWith("#")) continue;
    const parts = line.split(/\s+/);
    if (parts.length < 2) continue;
    const [keyType, b64] = parts;
    if (keyType !== "ssh-ed25519" && keyType !== "ssh-rsa") continue;
    try {
      const blob = base64ToBytes(b64);
      const r = new SshReader(blob);
      const innerType = r.readString();
      if (innerType !== keyType) continue;
      if (keyType === "ssh-ed25519") {
        const pub = r.readBytes();
        if (pub.length !== 32 || r.remaining() !== 0) continue;
        ed25519.push({ keyType, blob, pub });
      } else {
        const eRaw = r.readBytes();
        const nRaw = r.readBytes();
        if (r.remaining() !== 0) continue;
        const e = stripLeadingZero(eRaw);
        const n = stripLeadingZero(nRaw);
        if (n.length < MIN_RSA_MODULUS_BYTES || e.length === 0) continue;
        rsa.push({ keyType, blob, e, n });
      }
    } catch {
      // Skip malformed key lines safely
    }
  }
  return [...ed25519, ...rsa];
}

function stripLeadingZero(mpint) {
  let start = 0;
  while (start < mpint.length - 1 && mpint[start] === 0) {
    start += 1;
  }
  return mpint.subarray(start);
}

async function buildSshsigPreimage(messageBytes, namespace, reserved, hashAlgorithm) {
  const webHash = hashAlgorithm === "sha512" ? "SHA-512" : "SHA-256";
  const digest = new Uint8Array(await crypto.subtle.digest(webHash, messageBytes));
  return concatBytes(
    SSHSIG_MAGIC,
    encodeSshString(namespace),
    encodeSshString(reserved),
    encodeSshString(hashAlgorithm),
    encodeSshString(digest)
  );
}

async function verifyWithKey(key, parsedSig, preimage) {
  if (key.keyType === "ssh-ed25519") {
    if (parsedSig.sigAlg !== "ssh-ed25519" || parsedSig.sigBytes.length !== 64) {
      return false;
    }
    const cryptoKey = await crypto.subtle.importKey(
      "raw",
      key.pub,
      { name: "Ed25519" },
      false,
      ["verify"]
    );
    return crypto.subtle.verify("Ed25519", cryptoKey, parsedSig.sigBytes, preimage);
  }

  if (key.keyType === "ssh-rsa") {
    let hashName;
    if (parsedSig.sigAlg === "rsa-sha2-512") {
      hashName = "SHA-512";
    } else if (parsedSig.sigAlg === "rsa-sha2-256") {
      hashName = "SHA-256";
    } else {
      return false;
    }
    const jwk = {
      kty: "RSA",
      n: bytesToBase64Url(key.n),
      e: bytesToBase64Url(key.e),
      ext: false,
    };
    const cryptoKey = await crypto.subtle.importKey(
      "jwk",
      jwk,
      { name: "RSASSA-PKCS1-v1_5", hash: { name: hashName } },
      false,
      ["verify"]
    );
    return crypto.subtle.verify(
      { name: "RSASSA-PKCS1-v1_5" },
      cryptoKey,
      parsedSig.sigBytes,
      preimage
    );
  }

  return false;
}

/**
 * Verify an OpenSSH `SSHSIG` over `message` against one of the keys in `githubKeysText`.
 * Returns `{ valid: boolean, keyType?: string, reason?: string }`.
 */
export async function verifySshSignature(
  message,
  armoredSignature,
  githubKeysText,
  expectedNamespace = REQUIRED_NAMESPACE
) {
  let parsed;
  try {
    parsed = parseSshSignature(armoredSignature);
  } catch (err) {
    return { valid: false, reason: err.message };
  }

  if (parsed.namespace !== expectedNamespace) {
    return {
      valid: false,
      reason: `Invalid SSH signature namespace: expected '${expectedNamespace}', got '${parsed.namespace}'`,
    };
  }

  const keys = parseGithubKeys(githubKeysText);
  if (keys.length === 0) {
    return { valid: false, reason: "No supported SSH keys (ed25519 or rsa >= 2048-bit) found for GitHub user" };
  }

  const matchingKey = keys.find((k) => bytesEqual(k.blob, parsed.publicKeyBlob));
  if (!matchingKey) {
    return { valid: false, reason: "Signing key does not match any public SSH key on the GitHub account" };
  }

  const messageBytes = typeof message === "string" ? TEXT_ENCODER.encode(message) : message;
  const preimage = await buildSshsigPreimage(
    messageBytes,
    parsed.namespace,
    parsed.reserved,
    parsed.hashAlgorithm
  );

  try {
    const ok = await verifyWithKey(matchingKey, parsed, preimage);
    if (!ok) {
      return { valid: false, reason: "SSH signature verification failed" };
    }
    return { valid: true, keyType: matchingKey.keyType };
  } catch (err) {
    return { valid: false, reason: `Cryptographic verification error: ${err.message}` };
  }
}
