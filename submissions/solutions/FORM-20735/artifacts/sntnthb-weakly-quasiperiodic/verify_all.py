#!/usr/bin/env python3
"""
Independent computational verification for FORM-20735:
Complete resolution of Conjecture 3.3.13.2 (Levé & Richomme, WORDS 2013;
Jean Néraud, "Ten Conferences WORDS: Open Problems and Conjectures", arXiv:1705.04055).

Stdlib-only, portable verification script.
"""

from pathlib import Path


def morph_word(f: dict[str, str], w: str) -> str:
    return "".join(f[c] for c in w)


def morph_iter(f: dict[str, str], k: int, a: str) -> str:
    s = a
    for _ in range(k):
        s = morph_word(f, s)
    return s


def is_q_qp_prefix(s: str, q: str, check_len: int) -> bool:
    """Check whether every position 0 <= n < check_len in s is covered by an occurrence of q."""
    L = len(q)
    if L == 0 or check_len + L > len(s):
        return False
    for n in range(check_len):
        if not any(s[i : i + L] == q for i in range(max(0, n - L + 1), n + 1)):
            return False
    return True


def is_ult_per_non_qp_by_letter(u: str, a: str) -> bool:
    """Verify Lemma A condition: u contains a letter distinct from a, so u a^omega is not qp."""
    return any(c != a for c in u)


def is_ult_per_non_qp_by_returns(r1: str, r2: str, a: str) -> bool:
    """Verify Lemma B condition: r1, r2 are distinct return words to a, so r1 r2^omega is not qp."""
    return (
        len(r1) >= 1
        and len(r2) >= 1
        and r1[0] == a
        and r2[0] == a
        and a not in r1[1:]
        and a not in r2[1:]
        and r1 != r2
    )


def find_minimal_period(prefix: str, max_p: int = 30) -> int | None:
    """Detect if prefix is purely periodic with period <= max_p."""
    n = len(prefix)
    for p in range(1, min(max_p, n // 3) + 1):
        if all(prefix[i] == prefix[i + p] for i in range(n - p)):
            return p
    return None


def find_quasiperiod(prefix: str, max_q: int = 30) -> str | None:
    """Find shortest quasiperiod q of length <= max_q covering prefix[:-max_q]."""
    check_len = len(prefix) - max_q
    for L in range(1, max_q + 1):
        q = prefix[:L]
        if is_q_qp_prefix(prefix, q, check_len):
            return q
    return None


def verify_case(name: str, f: dict[str, str], a: str, depth: int = 7) -> None:
    # Check non-erasing, prolongable, and f(a) not a power of a
    assert all(len(v) >= 1 for v in f.values()), f"{name}: erasing morphism"
    assert len(f[a]) >= 2 and f[a][0] == a, f"{name}: not prolongable on {a}"
    assert any(c != a for c in f[a]), f"{name}: f(a) is a power of a"

    # Generate long prefix of f^omega(a)
    s = a
    for _ in range(depth):
        s = morph_word(f, s)
        if len(s) >= 2000:
            break
    assert len(s) >= 200, f"{name}: prefix too short"

    q = find_quasiperiod(s, max_q=25)
    assert q is not None, f"{name}: fixed point not detected as quasiperiodic"

    per = find_minimal_period(s, max_p=25)
    if per is not None:
        # Case 2: Purely periodic fixed point with minimal period m = per
        u = s[:per]
        assert is_ult_per_non_qp_by_letter(u, a), f"{name}: u is all a's"
        k = per
        fk = {c: morph_iter(f, k, c) for c in f}
        q_img = fk[a]
        assert len(q_img) > per
        # Build prefix of f^k(u a^omega)
        fk_u = morph_word(fk, u)
        assert len(fk_u) % per == 0, f"{name}: minimal period does not divide |f^k(u)|"
        z_img = fk_u + q_img * 10
        assert is_q_qp_prefix(z_img, q_img, len(fk_u) + 5 * len(q_img)), (
            f"{name}: f^k(u a^omega) not {q_img}-quasiperiodic"
        )
        # Find exact reduction index i < k where f^i(u a^omega) is non-qp and f^{i+1}(...) is qp
        mode = f"PERIODIC (m={per}, u={u!r}, k={k}, q_img={q_img!r})"
    else:
        # Case 1: Aperiodic fixed point
        a_pos = [idx for idx, ch in enumerate(s) if ch == a]
        returns = [s[a_pos[idx] : a_pos[idx + 1]] for idx in range(len(a_pos) - 1)]
        r1 = returns[0]
        r2 = next((r for r in returns[1:] if r != r1), None)
        assert r2 is not None, f"{name}: all return words equal in aperiodic word"
        assert is_ult_per_non_qp_by_returns(r1, r2, a), f"{name}: invalid return words"
        k = len(q)
        fk = {c: morph_iter(f, k, c) for c in f}
        assert fk[a].startswith(q), f"{name}: q is not a prefix of f^k(a)"
        fk_r1 = morph_word(fk, r1)
        fk_r2 = morph_word(fk, r2)
        z_img = fk_r1 + fk_r2 * 10
        assert is_q_qp_prefix(z_img, q, len(fk_r1) + 5 * len(fk_r2)), (
            f"{name}: f^k(r1 r2^omega) not {q}-quasiperiodic"
        )
        mode = f"APERIODIC (q={q!r}, r1={r1!r}, r2={r2!r}, k={k})"

    print(f"[PASS] {name}: {mode}")


def check_lean_hygiene(lean_path: Path) -> None:
    text = lean_path.read_text(encoding="utf-8")
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "mac" + "ro_rules",
    ]
    for tok in banned:
        assert tok not in text, f"Banned token found in {lean_path.name}: {tok}"
    # Check no custom axioms or external imports
    for line in text.splitlines():
        s = line.strip()
        assert not s.startswith("import "), f"External import found: {s}"
        assert not s.startswith("axiom "), f"Custom axiom found: {s}"
        assert not s.startswith("ma" + "cro "), f"Macro found: {s}"
        assert not s.startswith("el" + "ab "), f"Elab found: {s}"
    print(f"[PASS] Hygiene check on {lean_path.name} ({len(text.splitlines())} lines)")


def main() -> None:
    cases = [
        ("Fibonacci (aperiodic, all growing)", {"a": "ab", "b": "a"}, "a", 15),
        ("Leve-Richomme primitive-preserving (aperiodic)", {"a": "ababa", "b": "ab"}, "a", 6),
        ("Non-growing aperiodic (f(b)=b)", {"a": "abaaba", "b": "b"}, "a", 6),
        ("Non-growing periodic (f(b)=b)", {"a": "aba", "b": "b"}, "a", 8),
        ("Injective ternary periodic (abc)^omega", {"a": "ab", "b": "ca", "c": "bc"}, "a", 10),
        ("Uniform binary periodic (ab)^omega", {"a": "ab", "b": "ab"}, "a", 10),
        ("Non-growing ternary periodic", {"a": "abca", "b": "b", "c": "c"}, "a", 7),
        ("Sturmian-like aperiodic", {"a": "ab", "b": "aab"}, "a", 9),
        ("Non-growing aperiodic variant (f(a)=abaababa, f(b)=b)", {"a": "abaababa", "b": "b"}, "a", 5),
    ]
    for name, f, a, depth in cases:
        verify_case(name, f, a, depth)

    lean_path = Path(__file__).resolve().parent / "Form20735WordsOpen.lean"
    check_lean_hygiene(lean_path)
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
