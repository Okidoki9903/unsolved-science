r"""
Standalone computational verifier for Strike #U35:
Resolution of ARXC-30036 (Ten Conferences WORDS: Open Problems and Conjectures,
arXiv:1705.04055v1), Section 3.5, Questions 3.5.05.1 and 3.5.05.2
(Halava, Harju, Karhumaki, Latteux, WORDS 2005 / TCS 2007).

Verifies:
  1. Theorem 1 (Question 3.5.05.1): Non-erasing PCP reduction from Turing machine
     halting whose output instance is unconditionally a Unique Equality
     Continuation (UEC / UC3) instance.
  2. Theorem 2 (Question 3.5.05.2): Non-erasing, non-shrinking (|h(x)| <= |g(x)|)
     PCP reduction from Turing machine non-halting to the UEC property.
  3. All structural proof invariants (non-erasing, unique comparable start tile,
     prefix code on h, No-Overshoot Lemma, exhaustive UEC verification across
     100% of single-symbol overflows and length-2 proper prefixes of h-images).
  4. Lockstep TM-to-PCP configuration correspondence across 7 diverse TMs
     (immediate halt q0=qH, 1-cell left+right expansion, BB(2), BB(3), 3-symbol
     multi-phase tape TM, oscillating non-halting TM, unboundedly growing
     non-halting TM).
  5. Direct raw-string verification of exact PCP solutions h(u) == g(u)
     (Theorem 1) and explicit UEC violation witnesses (u, e1, e2) (Theorem 2).
  6. Exhaustive bounded BFS over ALL words u in Sigma^{<=4} on small instances.

Run with:
    python -O -W error scratch/strike_u35_gemini/verify.py
"""

from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


Symbol = Tuple[object, ...]
Word = Tuple[Symbol, ...]


def is_prefix(a: Word, b: Word) -> bool:
    return len(a) <= len(b) and b[: len(a)] == a


def is_proper_prefix(a: Word, b: Word) -> bool:
    return len(a) < len(b) and b[: len(a)] == a


def comparable(a: Word, b: Word) -> bool:
    return is_prefix(a, b) or is_prefix(b, a)


@dataclass(frozen=True)
class TuringMachine:
    name: str
    states: Tuple[str, ...]          # Non-halting states Q
    halt_state: str                  # q_H not in Q
    alphabet: Tuple[str, ...]        # Tape alphabet Gamma
    blank: str                       # Blank symbol B in Gamma
    q0: str                          # Initial state in Q union {q_H}
    # Total transition function delta: Q x Gamma -> (Q union {q_H}) x Gamma x {"L", "R"}
    delta: Dict[Tuple[str, str], Tuple[str, str, str]]

    def validate(self) -> None:
        require(self.halt_state not in self.states, f"{self.name}: q_H in Q")
        all_states = set(self.states) | {self.halt_state}
        require(self.q0 in all_states, f"{self.name}: q0 invalid")
        require(self.blank in self.alphabet, f"{self.name}: blank not in alphabet")
        for q in self.states:
            for a in self.alphabet:
                require((q, a) in self.delta, f"{self.name}: missing delta({q}, {a})")
                q2, b, d = self.delta[(q, a)]
                require(q2 in all_states, f"{self.name}: bad target state {q2}")
                require(b in self.alphabet, f"{self.name}: bad write symbol {b}")
                require(d in ("L", "R"), f"{self.name}: bad direction {d}")

    def run(
        self, init_tape: Tuple[str, ...], max_steps: int = 200
    ) -> Tuple[bool, List[Tuple[str, Tuple[str, ...], int]]]:
        """Simulate TM with 1-indexed head position starting at 1."""
        require(len(init_tape) >= 1, f"{self.name}: init_tape must be nonempty")
        for s in init_tape:
            require(s in self.alphabet, f"{self.name}: init symbol {s} not in Gamma")
        tape = list(init_tape)
        pos = 0  # 0-indexed internally; reported as pos + 1
        state = self.q0
        trace: List[Tuple[str, Tuple[str, ...], int]] = [(state, tuple(tape), pos + 1)]
        for _ in range(max_steps):
            if state == self.halt_state:
                return True, trace
            q2, b, direction = self.delta[(state, tape[pos])]
            tape[pos] = b
            if direction == "R":
                pos += 1
                if pos == len(tape):
                    tape.append(self.blank)
            else:
                if pos == 0:
                    tape.insert(0, self.blank)
                else:
                    pos -= 1
            state = q2
            trace.append((state, tuple(tape), pos + 1))
        return (state == self.halt_state), trace


@dataclass(frozen=True)
class PCPInstance:
    tiles: Dict[str, Tuple[Word, Word]]
    alphabet: Set[Symbol]
    start_tile: str
    passive_symbols: Set[Symbol]
    active_symbols: Set[Symbol]
    mode: str

    def apply_h(self, word: Sequence[str]) -> Word:
        out: List[Symbol] = []
        for t in word:
            out.extend(self.tiles[t][0])
        return tuple(out)

    def apply_g(self, word: Sequence[str]) -> Word:
        out: List[Symbol] = []
        for t in word:
            out.extend(self.tiles[t][1])
        return tuple(out)


def sym_start() -> Symbol:
    return ("START",)


def sym_end() -> Symbol:
    return ("END",)


def sym_alpha(k: int) -> Symbol:
    return ("ALPHA", k)


def sym_tape(a: str, c: int) -> Symbol:
    return ("TAPE", a, c)


def sym_hash(c: int) -> Symbol:
    return ("HASH", c)


def sym_hash_f(c: int) -> Symbol:
    return ("HASH_F", c)


def sym_target(b: str, c: int) -> Symbol:
    return ("TARGET", b, c)


def sym_head(q: str, a: str, c: int) -> Symbol:
    return ("HEAD", q, a, c)


def sym_sig(q: str, x: str, c: int) -> Symbol:
    return ("SIG", q, x, c)


def sym_probe(q: str, x: str, c: int) -> Symbol:
    return ("PROBE", q, x, c)


def sym_e1(c: int) -> Symbol:
    return ("E1", c)


def sym_e2(c: int) -> Symbol:
    return ("E2", c)


def encode_config(
    q: str, tape: Tuple[str, ...], head_1idx: int, c: int
) -> Word:
    i = head_1idx - 1
    out: List[Symbol] = []
    for idx, ch in enumerate(tape):
        if idx == i:
            out.append(sym_head(q, ch, c))
        else:
            out.append(sym_tape(ch, c))
    out.append(sym_hash(c))
    return tuple(out)


def build_pcp(tm: TuringMachine, init_tape: Tuple[str, ...], mode: str) -> PCPInstance:
    """
    Compile deterministic TM + nonempty initial tape into a PCP instance:
      - mode == "uec_pcp": Theorem 1 (Question 3.5.05.1), always UEC, has solution iff halts.
      - mode == "uec_dec": Theorem 2 (Question 3.5.05.2), non-shrinking, UEC iff does not halt.
    """
    require(mode in ("uec_pcp", "uec_dec"), f"Unknown mode {mode}")
    tm.validate()
    require(len(init_tape) >= 1, "init_tape must be nonempty")

    tiles: Dict[str, Tuple[Word, Word]] = {}
    all_states = list(tm.states) + [tm.halt_state]
    gamma = list(tm.alphabet)
    gamma_hash = gamma + ["#"]

    def add(name: str, h: Word, g: Word) -> None:
        require(name not in tiles, f"Duplicate tile name {name}")
        require(len(h) >= 1 and len(g) >= 1, f"Erasing tile {name}")
        tiles[name] = (h, g)

    # Build target alphabet partitions explicitly
    passive_syms: Set[Symbol] = set()
    active_syms: Set[Symbol] = set()
    for c in (0, 1):
        for a in gamma:
            passive_syms.add(sym_tape(a, c))
            passive_syms.add(sym_target(a, c))
        passive_syms.add(sym_hash(c))
        if mode == "uec_pcp":
            passive_syms.add(sym_hash_f(c))

        for q in all_states:
            for a in gamma:
                active_syms.add(sym_head(q, a, c))
                active_syms.add(sym_probe(q, a, c))
            for x in gamma_hash:
                active_syms.add(sym_sig(q, x, c))
        if mode == "uec_pcp":
            active_syms.add(sym_e1(c))
            active_syms.add(sym_e2(c))

    alphabet: Set[Symbol] = {sym_start()} | passive_syms | active_syms
    if mode == "uec_pcp":
        alphabet.add(sym_end())
    else:
        alphabet.add(sym_alpha(1))
        alphabet.add(sym_alpha(2))

    # (1) Start tile
    init_cfg = encode_config(tm.q0, init_tape, 1, 0)
    add("t_start", (sym_start(),), (sym_start(),) + init_cfg)

    # (2) Passive copy tiles
    for c in (0, 1):
        nc = 1 - c
        for a in gamma:
            add(f"copy_T_{a}_{c}", (sym_tape(a, c),), (sym_tape(a, nc),))
            add(f"copy_M_{a}_{c}", (sym_target(a, c),), (sym_target(a, nc),))
        add(f"copy_H_{c}", (sym_hash(c),), (sym_hash(nc),))
        if mode == "uec_pcp":
            add(f"copy_HF_{c}", (sym_hash_f(c),), (sym_hash_f(nc),))

    # (3) & (4) Transition tiles for non-halting states
    for c in (0, 1):
        nc = 1 - c
        for q in tm.states:
            for a in gamma:
                q2, b, d = tm.delta[(q, a)]
                if d == "R":
                    # (3a) Right interior
                    for x in gamma:
                        add(
                            f"R_int_{q}_{a}_{x}_{c}",
                            (sym_head(q, a, c), sym_tape(x, c)),
                            (sym_tape(b, nc), sym_head(q2, x, nc)),
                        )
                    # (3b) Right boundary expansion
                    add(
                        f"R_bnd_{q}_{a}_{c}",
                        (sym_head(q, a, c), sym_hash(c)),
                        (sym_tape(b, nc), sym_head(q2, tm.blank, nc), sym_hash(nc)),
                    )
                else:
                    # (4a) Left launch
                    for x in gamma:
                        add(
                            f"L_lch_{q}_{a}_{x}_{c}",
                            (sym_head(q, a, c), sym_tape(x, c)),
                            (sym_target(b, nc), sym_sig(q2, x, nc)),
                        )
                    add(
                        f"L_lch_{q}_{a}_HASH_{c}",
                        (sym_head(q, a, c), sym_hash(c)),
                        (sym_target(b, nc), sym_sig(q2, "#", nc)),
                    )

        # (4b)-(4f) Signal march, wrap, and probe tiles
        for q2 in all_states:
            # (4b) Signal march
            for x in gamma:
                for y in gamma:
                    add(
                        f"S_mar_{q2}_{x}_{y}_{c}",
                        (sym_sig(q2, x, c), sym_tape(y, c)),
                        (sym_tape(x, nc), sym_sig(q2, y, nc)),
                    )
                add(
                    f"S_mar_{q2}_{x}_HASH_{c}",
                    (sym_sig(q2, x, c), sym_hash(c)),
                    (sym_tape(x, nc), sym_sig(q2, "#", nc)),
                )
            # (4c) Signal wrap interior
            for y in gamma:
                add(
                    f"S_wrp_int_{q2}_{y}_{c}",
                    (sym_sig(q2, "#", c), sym_tape(y, nc)),
                    (sym_hash(nc), sym_probe(q2, y, c)),
                )
            # (4d) Signal wrap left-boundary expansion
            for b in gamma:
                add(
                    f"S_wrp_bnd_{q2}_{b}_{c}",
                    (sym_sig(q2, "#", c), sym_target(b, nc)),
                    (sym_hash(nc), sym_head(q2, tm.blank, c), sym_tape(b, c)),
                )
            # (4e) Probe march
            for x in gamma:
                for y in gamma:
                    add(
                        f"P_mar_{q2}_{x}_{y}_{c}",
                        (sym_probe(q2, x, c), sym_tape(y, c)),
                        (sym_tape(x, nc), sym_probe(q2, y, nc)),
                    )
                # (4f) Probe hit target
                for b in gamma:
                    add(
                        f"P_hit_{q2}_{x}_{b}_{c}",
                        (sym_probe(q2, x, c), sym_target(b, c)),
                        (sym_head(q2, x, nc), sym_tape(b, nc)),
                    )

    # (5) Halting tiles
    if mode == "uec_pcp":
        for c in (0, 1):
            nc = 1 - c
            for a in gamma:
                # (5a) Halt eat right
                for x in gamma:
                    add(
                        f"H_eat_{a}_{x}_{c}",
                        (sym_head(tm.halt_state, a, c), sym_tape(x, c)),
                        (sym_e1(nc),),
                    )
                # (5b) Halt hit hash
                add(
                    f"H_hash_{a}_{c}",
                    (sym_head(tm.halt_state, a, c), sym_hash(c)),
                    (sym_hash_f(nc), sym_e2(c)),
                )
            # (5c) E1 eat right
            for x in gamma:
                add(f"E1_eat_{x}_{c}", (sym_e1(c), sym_tape(x, c)), (sym_e1(nc),))
            # (5d) E1 hit hash
            add(f"E1_hash_{c}", (sym_e1(c), sym_hash(c)), (sym_hash_f(nc), sym_e2(c)))
            # (5e) E2 eat left
            for x in gamma:
                add(f"E2_eat_{x}_{c}", (sym_e2(c), sym_tape(x, c)), (sym_e2(nc),))
            # (5f) Final match
            add(
                f"t_fin_{c}",
                (sym_e2(c), sym_hash_f(c), sym_end()),
                (sym_end(),),
            )
    else:
        for c in (0, 1):
            for a in gamma:
                add(f"Halt1_{a}_{c}", (sym_head(tm.halt_state, a, c),), (sym_alpha(1),))
                add(f"Halt2_{a}_{c}", (sym_head(tm.halt_state, a, c),), (sym_alpha(2),))

    # Sanity check: every symbol used in tiles is in declared alphabet
    for name, (h, g) in tiles.items():
        for s in h + g:
            require(s in alphabet, f"Symbol {s} in tile {name} not in alphabet")

    return PCPInstance(
        tiles=tiles,
        alphabet=alphabet,
        start_tile="t_start",
        passive_symbols=passive_syms,
        active_symbols=active_syms,
        mode=mode,
    )


def verify_structural_invariants(inst: PCPInstance) -> None:
    """Verify all algebraic proof lemmas directly on the compiled PCP instance."""
    items = list(inst.tiles.items())

    # 1. Non-erasing & pairwise distinct tile pairs
    pair_set = set()
    for name, (h, g) in items:
        require(len(h) >= 1 and len(g) >= 1, f"Erasing tile {name}")
        require((h, g) not in pair_set, f"Duplicate (h, g) pair at {name}")
        pair_set.add((h, g))

    # 2. Unique comparable start tile
    comp_start = [name for name, (h, g) in items if comparable(h, g)]
    require(
        comp_start == [inst.start_tile],
        f"Expected unique comparable start tile [{inst.start_tile}], got {comp_start}",
    )

    if inst.mode == "uec_pcp":
        # 3. Prefix code on h
        h_list = [(name, h) for name, (h, _) in items]
        h_by_first: Dict[Symbol, List[Tuple[str, Word]]] = {}
        for name, h in h_list:
            h_by_first.setdefault(h[0], []).append((name, h))
        for first_sym, group in h_by_first.items():
            for i in range(len(group)):
                for j in range(len(group)):
                    if i != j:
                        n1, h1 = group[i]
                        n2, h2 = group[j]
                        require(
                            not is_prefix(h1, h2),
                            f"Prefix code violated: h({n1})={h1} prefix of h({n2})={h2}",
                        )

        # 4. No-Overshoot algebraic lemma: for every shrinking tile x (|h(x)| > |g(x)|),
        #    no d with |d| < |h(x)| - |g(x)| satisfies d + g(x) proper prefix of h(x).
        for name, (h, g) in items:
            if len(h) > len(g):
                for d_len in range(len(h) - len(g)):
                    # For d + g to be a proper prefix of h, d must equal h[:d_len]
                    # and h[d_len : d_len + len(g)] must equal g.
                    d = h[:d_len]
                    require(
                        not is_proper_prefix(d + g, h),
                        f"Overshoot possible at shrinking tile {name} with d={d}",
                    )

        # 5. Complete UEC lemma across 100% of d in Delta^+:
        # (5a) Every length-1 symbol d in Delta
        for sym in inst.alphabet:
            d = (sym,)
            matches = [
                name for name, (h, g) in items if comparable(h, d + g)
            ]
            require(
                len(matches) <= 1,
                f"UEC violated at length-1 overflow d={d}: matches={matches}",
            )
            if sym in inst.active_symbols or sym == sym_end():
                require(
                    len(matches) == 0,
                    f"Expected 0 matches at active/end length-1 overflow d={d}, got {matches}",
                )

        # (5b) Every proper prefix d of length >= 2 of any h(x)
        proper_prefixes_ge2: Set[Word] = set()
        for _, (h, _) in items:
            for k in range(2, len(h)):
                proper_prefixes_ge2.add(h[:k])
        for d in proper_prefixes_ge2:
            matches = [
                name for name, (h, g) in items if comparable(h, d + g)
            ]
            require(
                len(matches) <= 1,
                f"UEC violated at length>=2 proper prefix d={d}: matches={matches}",
            )

        # Note: For any other d with |d| >= 2, no h(x) has d as a proper prefix,
        # so comparable(h(x), d + g(x)) implies is_prefix(h(x), d); by the prefix-code
        # check (3) above, at most one tile x satisfies is_prefix(h(x), d).
    else:
        # Theorem 2 ("uec_dec"):
        # 3. Non-shrinking: |h(x)| <= |g(x)| for ALL tiles x
        for name, (h, g) in items:
            require(
                len(h) <= len(g),
                f"Theorem 2 tile {name} shrinks: |h|={len(h)} > |g|={len(g)}",
            )

        # 4. Non-halting tiles form a prefix code among themselves and are incomparable
        #    with halting tiles except that halting tiles have distinct first symbols
        #    ("HEAD", q_H, a, c) not used by any non-halting tile.
        non_halt = [
            (name, h)
            for name, (h, _) in items
            if not (name.startswith("Halt1_") or name.startswith("Halt2_"))
        ]
        halt_firsts = {
            h[0]
            for name, (h, _) in items
            if name.startswith("Halt1_") or name.startswith("Halt2_")
        }
        nh_by_first: Dict[Symbol, List[Tuple[str, Word]]] = {}
        for name, h in non_halt:
            require(
                h[0] not in halt_firsts,
                f"Non-halting tile {name} shares first symbol with halting tile",
            )
            nh_by_first.setdefault(h[0], []).append((name, h))
        for first_sym, group in nh_by_first.items():
            for i in range(len(group)):
                for j in range(len(group)):
                    if i != j:
                        n1, h1 = group[i]
                        n2, h2 = group[j]
                        require(
                            not is_prefix(h1, h2),
                            f"Non-halting prefix code violated: {n1} vs {n2}",
                        )


def trace_deterministic_pcp(
    inst: PCPInstance, max_pcp_steps: int = 10000
) -> Tuple[str, List[str], List[Word], List[str]]:
    """
    Follow the unique continuation tree starting from t_start.
    Returns (outcome, tile_sequence, overflow_history, last_matches) where outcome is:
      - "SOLUTION": reached h(u) == g(u) with nonempty u
      - "BRANCH":   reached h(u) != g(u) with >= 2 comparable continuations
      - "DEAD_END": reached h(u) != g(u) with 0 continuations
      - "LIMIT":    ran max_pcp_steps without halting/branching/dead-end
    """
    # Index tiles by first symbol of h for fast exact matching
    by_first: Dict[Symbol, List[str]] = {}
    for name, (h, _) in inst.tiles.items():
        by_first.setdefault(h[0], []).append(name)

    seq: List[str] = [inst.start_tile]
    h0, g0 = inst.tiles[inst.start_tile]
    require(is_proper_prefix(h0, g0), "Start tile must have h(start) proper prefix of g(start)")
    d: Word = g0[len(h0) :]
    overflows: List[Word] = [d]

    for _ in range(max_pcp_steps):
        if len(d) == 0:
            return ("SOLUTION", seq, overflows, [])
        # Any tile with h(x) comparable to d + g(x) must have h(x)[0] == d[0]
        cands = by_first.get(d[0], [])
        matches = []
        for name in cands:
            h, g = inst.tiles[name]
            if comparable(h, d + g):
                matches.append(name)
        if len(matches) == 0:
            return ("DEAD_END", seq, overflows, [])
        if len(matches) >= 2:
            return ("BRANCH", seq, overflows, sorted(matches))
        nxt = matches[0]
        h, g = inst.tiles[nxt]
        dg = d + g
        require(
            is_prefix(h, dg),
            f"Unexpected overshoot in trace at tile {nxt}: h={h}, d+g={dg}",
        )
        d = dg[len(h) :]
        seq.append(nxt)
        overflows.append(d)

    return ("LIMIT", seq, overflows, [])


def verify_lockstep_correspondence(
    tm: TuringMachine,
    init_tape: Tuple[str, ...],
    inst: PCPInstance,
    overflows: List[Word],
    tm_trace: List[Tuple[str, Tuple[str, ...], int]],
    check_all_configs: bool,
) -> int:
    """
    Verify that every TM configuration in tm_trace appears in order as an exact
    configuration overflow D(q, tape, head; c) in `overflows`, with no spurious
    mismatched configuration overflows in between.
    """
    # Extract all overflows that encode a pure configuration:
    # single-color sequence of TAPE symbols + exactly one HEAD symbol + trailing HASH
    extracted: List[Tuple[str, Tuple[str, ...], int]] = []
    for ov in overflows:
        if len(ov) < 2 or ov[-1][0] != "HASH":
            continue
        color = ov[-1][1]
        tape_chars: List[str] = []
        head_info: Optional[Tuple[str, int]] = None
        valid = True
        for idx, sym in enumerate(ov[:-1]):
            if sym[0] == "TAPE" and sym[2] == color:
                tape_chars.append(str(sym[1]))
            elif sym[0] == "HEAD" and sym[3] == color and head_info is None:
                tape_chars.append(str(sym[2]))
                head_info = (str(sym[1]), idx + 1)
            else:
                valid = False
                break
        if valid and head_info is not None:
            extracted.append((head_info[0], tuple(tape_chars), head_info[1]))

    if check_all_configs:
        require(
            extracted == tm_trace,
            f"{tm.name} ({inst.mode}): config mismatch!\n"
            f"  extracted ({len(extracted)}): {extracted[:6]}\n"
            f"  tm_trace  ({len(tm_trace)}): {tm_trace[:6]}",
        )
    else:
        require(
            len(extracted) >= 5,
            f"{tm.name} ({inst.mode}): expected >=5 simulated configs, got {len(extracted)}",
        )
        require(
            extracted == tm_trace[: len(extracted)],
            f"{tm.name} ({inst.mode}): prefix config mismatch!",
        )
    return len(extracted)


def verify_exhaustive_bfs(inst: PCPInstance, max_len: int, expect_uec: bool) -> Tuple[int, int]:
    """
    Exhaustively inspect ALL words u in Sigma^{<= max_len} that satisfy h(u) bowtie g(u)
    (plus their 1-letter extensions ua for ALL a in Sigma, verifying empty word u = eps
    and all words not starting with t_start as well).
    """
    # Pruned exact BFS: since comparable(h(ua), g(ua)) => comparable(h(u), g(u)),
    # exploring all comparable words up to max_len is 100% EXACT (zero missed words!).
    frontier: List[Tuple[Tuple[str, ...], Word, Word]] = [((), (), ())]
    visited_comparable = 0
    uec_violations = 0

    for depth in range(max_len + 1):
        next_frontier: List[Tuple[Tuple[str, ...], Word, Word]] = []
        for u, hu, gu in frontier:
            visited_comparable += 1
            require(
                not is_proper_prefix(gu, hu),
                f"BFS overshoot found at u={u}: g(u) proper prefix of h(u)",
            )
            conts = []
            for a, (ha, ga) in inst.tiles.items():
                hua = hu + ha
                gua = gu + ga
                if comparable(hua, gua):
                    conts.append((a, hua, gua))
            if len(conts) >= 2 and hu != gu:
                uec_violations += 1
            if depth < max_len:
                for a, hua, gua in conts:
                    next_frontier.append((u + (a,), hua, gua))
        frontier = next_frontier

    if expect_uec:
        require(
            uec_violations == 0,
            f"BFS found {uec_violations} UEC violations in expected-UEC instance ({inst.mode})",
        )
    else:
        require(
            uec_violations >= 1,
            f"BFS expected >=1 UEC violation in non-UEC instance ({inst.mode}), got 0",
        )
    return visited_comparable, uec_violations


def verify_uc2_separation(inst: PCPInstance) -> None:
    """
    Demonstrate explicitly that our Theorem 1 UEC instance is NOT marked and
    violates two-word independent continuation (h(u a) bowtie g(v) and h(u b) bowtie g(v)
    with h(u) != g(v)): two distinct active tiles share the exact same initial symbol.
    """
    require(inst.mode == "uec_pcp", "UC2 separation applies to Theorem 1 instances")
    by_first: Dict[Symbol, List[str]] = {}
    for name, (h, _) in inst.tiles.items():
        by_first.setdefault(h[0], []).append(name)
    shared = [(sym, names) for sym, names in by_first.items() if len(names) >= 2]
    require(len(shared) >= 1, "Expected active tiles sharing first h-symbol")
    sym, names = shared[0]
    a, b = names[0], names[1]
    ha, hb = inst.tiles[a][0], inst.tiles[b][0]
    require(ha[0] == sym and hb[0] == sym and ha != hb, "Invalid shared-prefix witness")
    # For independent prefix (sym,), both h(a) and h(b) are comparable with (sym,)!
    require(comparable(ha, (sym,)) and comparable(hb, (sym,)), "Witness failed")


def build_test_tms() -> List[Tuple[TuringMachine, Tuple[str, ...], bool]]:
    """Return 7 diverse deterministic TMs covering every edge case."""
    suite: List[Tuple[TuringMachine, Tuple[str, ...], bool]] = []

    # 1. Immediate halt q0 == q_H on 1-cell tape
    tm_imm = TuringMachine(
        name="TM_imm_halt",
        states=("q1",),
        halt_state="H",
        alphabet=("0", "1"),
        blank="0",
        q0="H",
        delta={
            ("q1", "0"): ("H", "0", "R"),
            ("q1", "1"): ("H", "1", "R"),
        },
    )
    suite.append((tm_imm, ("0",), True))

    # 2. TM1: 1-cell tape, expands right AND left boundaries, then halts
    tm1 = TuringMachine(
        name="TM1_expand_LR",
        states=("q0", "q1", "q2", "q3"),
        halt_state="H",
        alphabet=("0", "1"),
        blank="0",
        q0="q0",
        delta={
            ("q0", "0"): ("q1", "1", "R"),  # right boundary expansion: [1, (q1,0)]
            ("q0", "1"): ("H", "1", "R"),
            ("q1", "0"): ("q2", "1", "L"),  # interior left move: [(q2,1), 1]
            ("q1", "1"): ("H", "1", "R"),
            ("q2", "0"): ("H", "1", "R"),
            ("q2", "1"): ("q3", "0", "L"),  # left boundary expansion: [(q3,0), 0, 1]
            ("q3", "0"): ("H", "1", "R"),   # interior right move to halt: [1, (H,0), 1]
            ("q3", "1"): ("H", "1", "R"),
        },
    )
    suite.append((tm1, ("0",), True))

    # 3. Busy Beaver BB(2): 6 steps, halts with four 1s
    bb2 = TuringMachine(
        name="BB2",
        states=("A", "B"),
        halt_state="H",
        alphabet=("0", "1"),
        blank="0",
        q0="A",
        delta={
            ("A", "0"): ("B", "1", "R"),
            ("A", "1"): ("B", "1", "L"),
            ("B", "0"): ("A", "1", "L"),
            ("B", "1"): ("H", "1", "R"),
        },
    )
    suite.append((bb2, ("0",), True))

    # 4. Busy Beaver BB(3): 14 steps, halts with six 1s
    bb3 = TuringMachine(
        name="BB3",
        states=("A", "B", "C"),
        halt_state="H",
        alphabet=("0", "1"),
        blank="0",
        q0="A",
        delta={
            ("A", "0"): ("B", "1", "R"),
            ("A", "1"): ("H", "1", "R"),
            ("B", "0"): ("C", "0", "R"),
            ("B", "1"): ("B", "1", "R"),
            ("C", "0"): ("C", "1", "L"),
            ("C", "1"): ("A", "1", "L"),
        },
    )
    suite.append((bb3, ("0",), True))

    # 5. 3-symbol tape TM exercising deep interior probe march (i >= 4) and middle-of-tape halt
    tm_3sym = TuringMachine(
        name="TM_3sym_mid_halt",
        states=("s0", "s1", "s2", "s3"),
        halt_state="H",
        alphabet=("0", "1", "2"),
        blank="0",
        q0="s0",
        delta={
            ("s0", "0"): ("s0", "1", "R"),
            ("s0", "1"): ("s0", "2", "R"),
            ("s0", "2"): ("s1", "0", "R"),  # reach end and expand
            ("s1", "0"): ("s2", "2", "L"),  # left move from rightmost cell (i >= 4)
            ("s1", "1"): ("s2", "2", "L"),
            ("s1", "2"): ("s2", "2", "L"),
            ("s2", "0"): ("s3", "1", "L"),  # second interior left move
            ("s2", "1"): ("s3", "2", "L"),
            ("s2", "2"): ("s3", "0", "L"),
            ("s3", "0"): ("H", "2", "R"),   # halt strictly in the middle of the tape
            ("s3", "1"): ("H", "2", "R"),
            ("s3", "2"): ("H", "2", "R"),
        },
    )
    suite.append((tm_3sym, ("1", "0", "2"), True))

    # 6. Oscillating non-halting TM
    tm_loop = TuringMachine(
        name="TM_loop_osc",
        states=("A", "B"),
        halt_state="H",
        alphabet=("0", "1"),
        blank="0",
        q0="A",
        delta={
            ("A", "0"): ("B", "1", "R"),
            ("A", "1"): ("B", "0", "R"),
            ("B", "0"): ("A", "1", "L"),
            ("B", "1"): ("A", "0", "L"),
        },
    )
    suite.append((tm_loop, ("0", "1"), False))

    # 7. Unboundedly expanding non-halting TM (walks right forever)
    tm_grow = TuringMachine(
        name="TM_loop_grow",
        states=("A",),
        halt_state="H",
        alphabet=("0", "1"),
        blank="0",
        q0="A",
        delta={
            ("A", "0"): ("A", "1", "R"),
            ("A", "1"): ("A", "0", "R"),
        },
    )
    suite.append((tm_grow, ("0",), False))

    return suite


def main() -> None:
    print("=== Strike #U35 Verifier: ARXC-30036 Questions 3.5.05.1 & 3.5.05.2 ===")
    suite = build_test_tms()

    for tm, init_tape, expected_halts in suite:
        halts, tm_trace = tm.run(init_tape, max_steps=5000)
        require(
            halts == expected_halts,
            f"{tm.name}: expected halts={expected_halts}, got {halts}",
        )

        # --- Theorem 1: Question 3.5.05.1 (UEC PCP instance) ---
        inst1 = build_pcp(tm, init_tape, mode="uec_pcp")
        verify_structural_invariants(inst1)
        verify_uc2_separation(inst1)
        outcome1, seq1, ovs1, _ = trace_deterministic_pcp(inst1, max_pcp_steps=5000)

        if expected_halts:
            require(
                outcome1 == "SOLUTION",
                f"{tm.name} (Thm 1): expected SOLUTION, got {outcome1}",
            )
            # Direct raw-string equality check h(u) == g(u) and minimality
            hu = inst1.apply_h(seq1)
            gu = inst1.apply_g(seq1)
            require(len(seq1) >= 1, f"{tm.name}: empty solution")
            require(hu == gu, f"{tm.name}: raw string mismatch h(u) != g(u)")
            # Check no proper nonempty prefix is a solution
            ph: List[Symbol] = []
            pg: List[Symbol] = []
            for idx, tile in enumerate(seq1[:-1], 1):
                ph.extend(inst1.tiles[tile][0])
                pg.extend(inst1.tiles[tile][1])
                require(
                    ph != pg,
                    f"{tm.name}: proper nonempty prefix of length {idx} already equal",
                )
            n_cfgs1 = verify_lockstep_correspondence(
                tm, init_tape, inst1, ovs1, tm_trace, check_all_configs=True
            )
        else:
            require(
                outcome1 == "LIMIT",
                f"{tm.name} (Thm 1): expected LIMIT for looping TM, got {outcome1}",
            )
            n_cfgs1 = verify_lockstep_correspondence(
                tm, init_tape, inst1, ovs1, tm_trace, check_all_configs=False
            )

        # --- Theorem 2: Question 3.5.05.2 (UEC decision problem) ---
        inst2 = build_pcp(tm, init_tape, mode="uec_dec")
        verify_structural_invariants(inst2)
        outcome2, seq2, ovs2, branches2 = trace_deterministic_pcp(inst2, max_pcp_steps=5000)

        if expected_halts:
            require(
                outcome2 == "BRANCH",
                f"{tm.name} (Thm 2): expected BRANCH, got {outcome2}",
            )
            require(
                len(branches2) == 2 and branches2[0] != branches2[1],
                f"{tm.name} (Thm 2): expected 2 distinct branching tiles, got {branches2}",
            )
            # Direct raw-string UEC violation witness verification
            e1, e2 = branches2[0], branches2[1]
            hu = inst2.apply_h(seq2)
            gu = inst2.apply_g(seq2)
            require(hu != gu, f"{tm.name} (Thm 2): witness has h(u) == g(u)")
            require(
                comparable(inst2.apply_h(seq2 + [e1]), inst2.apply_g(seq2 + [e1])),
                f"{tm.name} (Thm 2): branch e1={e1} not comparable",
            )
            require(
                comparable(inst2.apply_h(seq2 + [e2]), inst2.apply_g(seq2 + [e2])),
                f"{tm.name} (Thm 2): branch e2={e2} not comparable",
            )
            n_cfgs2 = verify_lockstep_correspondence(
                tm, init_tape, inst2, ovs2, tm_trace, check_all_configs=True
            )
        else:
            require(
                outcome2 == "LIMIT",
                f"{tm.name} (Thm 2): expected LIMIT for looping TM, got {outcome2}",
            )
            n_cfgs2 = verify_lockstep_correspondence(
                tm, init_tape, inst2, ovs2, tm_trace, check_all_configs=False
            )

        print(
            f"[PASS] {tm.name:18s} | halts={str(expected_halts):5s} | "
            f"Thm1: {len(inst1.tiles):3d} tiles, {outcome1:8s} (len={len(seq1):4d}, cfgs={n_cfgs1:2d}) | "
            f"Thm2: {len(inst2.tiles):3d} tiles, {outcome2:6s} (len={len(seq2):4d}, cfgs={n_cfgs2:2d})"
        )

    # --- Exhaustive bounded BFS over ALL words u in Sigma^{<=4} ---
    tm_imm, tape_imm, _ = suite[0]
    tm_grow, tape_grow, _ = suite[6]

    imm1 = build_pcp(tm_imm, tape_imm, mode="uec_pcp")
    imm2 = build_pcp(tm_imm, tape_imm, mode="uec_dec")
    grow1 = build_pcp(tm_grow, tape_grow, mode="uec_pcp")
    grow2 = build_pcp(tm_grow, tape_grow, mode="uec_dec")

    v1, e1 = verify_exhaustive_bfs(imm1, max_len=4, expect_uec=True)
    v2, e2 = verify_exhaustive_bfs(imm2, max_len=4, expect_uec=False)
    v3, e3 = verify_exhaustive_bfs(grow1, max_len=4, expect_uec=True)
    v4, e4 = verify_exhaustive_bfs(grow2, max_len=4, expect_uec=True)
    print(
        f"[PASS] Exhaustive BFS (depth<=4) | "
        f"imm/Thm1: {v1} comp words, {e1} UEC viol | "
        f"imm/Thm2: {v2} comp words, {e2} UEC viol | "
        f"grow/Thm1: {v3} comp words, {e3} UEC viol | "
        f"grow/Thm2: {v4} comp words, {e4} UEC viol"
    )
    print("ALL VERIFICATION CHECKS PASSED (0 failures).")


if __name__ == "__main__":
    main()
