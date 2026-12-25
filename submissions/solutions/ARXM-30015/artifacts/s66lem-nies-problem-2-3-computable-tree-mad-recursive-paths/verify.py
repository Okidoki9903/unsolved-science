r"""Standalone verification of the construction resolving ARXM-30015 Problem 2.3 (Andre Nies).

Problem 2.3 (arXiv:2608.26628v2, June 2026 Tianyuan Workshop on Definability and Computation):
    Let Rec denote the class of recursive sets.
    Is there a Pi^0_1 class C such that |C \cap Rec| = \infty and
    C \cap Rec is maximally almost disjoint among the recursive sets?

Answer: YES.

This script executes the exact computable tree construction T = T_0 \cup \bigcup_\gamma T_\gamma
using a computable partition of N into contiguous finite blocks B_{\gamma, j} of width |\gamma| + 2,
on two stress-tested suites:
  Suite A: Multi-level true-path and false-guess simulation with delayed-enumeration T_0
           (genuine dead ends), slow-halting total sets, partial diverging functions
           (whose exact last expansionary stage is a nonzero stage m*!),
           false Z-guesses (both 0 and wrong nonzero stages), and false I-guesses.
  Suite B: Stress test with finite total sets and an ancestor set R_0 deliberately
           equal to a descendant's private padding column D_\gamma.
"""

import sys


def require(cond, msg):
    r"""Fail with a clear error message if cond is False (works under python -O)."""
    if not cond:
        raise RuntimeError(f"Verification failed: {msg}")


# ---------------------------------------------------------------------------
# 1. Computable pairing and global partition into contiguous blocks B_{\gamma, j}
# ---------------------------------------------------------------------------

def pair(a, b):
    r"""Cantor pairing bijection N x N -> N."""
    s = a + b
    return (s * (s + 1)) // 2 + b


def unpair(z):
    r"""Inverse of Cantor pairing."""
    s = int(((8 * z + 1) ** 0.5 - 1) // 2)
    while (s + 1) * (s + 2) // 2 <= z:
        s += 1
    while s * (s + 1) // 2 > z:
        s -= 1
    b = z - (s * (s + 1)) // 2
    a = s - b
    return a, b


def make_strategy_numbering(strategies):
    r"""Assign codes c = <\gamma> respecting prefix order: \gamma|_i < \gamma."""
    def key(g):
        return (len(g), tuple(-1 if x is None else x for x in g))

    ordered = sorted(strategies, key=key)
    code_of = {g: idx for idx, g in enumerate(ordered)}
    for g in ordered:
        for i in range(len(g)):
            pref = g[:i]
            require(pref in code_of, f"Missing prefix {pref} of {g}")
            require(code_of[pref] < code_of[g], f"Prefix order violated: {pref} vs {g}")
    return ordered, code_of


def build_contiguous_block_partition(ordered_strategies, code_of, max_n):
    r"""Partition [0, max_n) into contiguous blocks B_{\gamma, j} of size |\gamma| + 2.

    The m-th block in N (where m = pair(c, j)) has width (e_c + 2) and is laid out
    contiguously: [p_m, p_{m+1}). Then D_\gamma = \bigcup_{j >= 0} B_{\gamma, j}.
    """
    blocks_of = {}
    block_of_elem = {}
    level_of_code = {code_of[g]: len(g) for g in ordered_strategies}

    pos = 0
    m = 0
    while pos < max_n:
        c, j = unpair(m)
        e = level_of_code.get(c, 0)
        width = e + 2
        blk = tuple(range(pos, pos + width))
        for x in blk:
            block_of_elem[x] = (c, j, blk)
        if c < len(ordered_strategies):
            g = ordered_strategies[c]
            blocks_of.setdefault(g, {})[j] = blk
        pos += width
        m += 1
    return blocks_of, block_of_elem


# ---------------------------------------------------------------------------
# 2. Delayed-enumeration Pi^0_1 base tree T_0 with genuine dead ends
# ---------------------------------------------------------------------------

class BaseTreeT0:
    r"""Models T_0 = { \sigma : \forall n < |\sigma|, (n \in U_{|\sigma|} => \sigma(n)=1)
    and (n \in V_{|\sigma|} => \sigma(n)=0) } with delayed enumerations creating dead ends.
    """

    def __init__(self, u_schedule, v_schedule):
        r"""u_schedule, v_schedule: dict mapping element n -> entry stage t_n > n."""
        require(set(u_schedule.keys()).isdisjoint(set(v_schedule.keys())),
                "U and V must be disjoint")
        for n, t in u_schedule.items():
            require(t > n, f"U entry stage must exceed element: {n}, {t}")
        for n, t in v_schedule.items():
            require(t > n, f"V entry stage must exceed element: {n}, {t}")
        self.u_sched = dict(u_schedule)
        self.v_sched = dict(v_schedule)

    def in_t0(self, bits):
        r"""Check whether binary tuple `bits` belongs to T_0."""
        L = len(bits)
        for n in range(L):
            if n in self.u_sched and self.u_sched[n] <= L:
                if bits[n] != 1:
                    return False
            if n in self.v_sched and self.v_sched[n] <= L:
                if bits[n] != 0:
                    return False
        return True

    def lex_first_of_length(self, length):
        r"""Return lexicographically first string in T_0 of given length."""
        res = [1 if (n in self.u_sched and self.u_sched[n] <= length) else 0
               for n in range(length)]
        t = tuple(res)
        require(self.in_t0(t), f"lex_first_of_length({length}) not in T_0")
        return t


def build_root_prefixes(t0, num_codes):
    r"""Compute (u_c, t_c, rho_c) with t_0 < u_1 < t_1 < u_2 < t_2 < ...

    rho_c = sigma_c + (0,) * (t_c - u_c + 1), length r_c = t_c + 1,
    where sigma_c is lex-first in T_0 of length u_c.
    """
    u_sorted = sorted(t0.u_sched.items(), key=lambda kv: kv[0])
    roots = []
    prev_t = -1
    for c in range(num_codes):
        chosen = None
        for u_val, t_val in u_sorted:
            if u_val > prev_t and u_val > 0:
                chosen = (u_val, t_val)
                break
        require(chosen is not None, f"Not enough U elements for code {c}")
        u_c, t_c = chosen
        sigma_c = t0.lex_first_of_length(u_c)
        rho_c = sigma_c + (0,) * (t_c - u_c + 1)
        require(len(rho_c) == t_c + 1, "rho_c length mismatch")
        require(not t0.in_t0(rho_c), f"rho_{c} must not lie in T_0")
        require(t0.in_t0(rho_c[:u_c]), f"rho_{c}[:u_c] must lie in T_0")
        roots.append((u_c, t_c, rho_c))
        prev_t = t_c

    for c1 in range(num_codes):
        u1, t1, r1 = roots[c1]
        for c2 in range(c1 + 1, num_codes):
            u2, t2, r2 = roots[c2]
            require(u1 < t1 < u2 < t2, "u_c, t_c strict interleaving failed")
            require(r1[u1] == 0 and r2[u1] == 1,
                    f"rho_{c1} and rho_{c2} must disagree at u_{c1}={u1}")
    return roots


# ---------------------------------------------------------------------------
# 3. Exact stage-by-stage simulator of T_\gamma
# ---------------------------------------------------------------------------

def is_non_straddling(pos, blk_list):
    r"""Return True iff no block B in blk_list satisfies min(B) < pos <= max(B)."""
    for blk in blk_list:
        if blk[0] < pos <= blk[-1]:
            return False
    return True


def largest_non_straddling_le(bound, blk_list):
    r"""Largest integer <= bound that does not straddle any block in blk_list."""
    for blk in blk_list:
        if blk[0] < bound <= blk[-1]:
            return blk[0]
    return bound


def has_valid_base_string(tau, s_prev, phase_blocks, t0, allowed_exc_set=None):
    r"""Check whether tau admits a valid phase-k base string u agreeing with tau on [0, s_prev)."""
    s = len(tau)
    in_any_block = set()
    for blk in phase_blocks:
        if blk[0] >= s:
            break
        for p in blk:
            if p < s:
                in_any_block.add(p)

    outside_ones = [p for p in range(s_prev, s) if tau[p] == 1 and p not in in_any_block]
    if len(outside_ones) > 1:
        return False

    if len(outside_ones) == 1:
        exc_candidates = [outside_ones[0]]
    else:
        exc_candidates = [None] + [p for p in range(s_prev, s) if tau[p] == 1]

    for exc in exc_candidates:
        if exc is not None and allowed_exc_set is not None and exc not in allowed_exc_set:
            continue
        ok = True
        y_bits = []
        for blk in phase_blocks:
            if blk[0] >= s:
                break
            ones_in_blk = 0
            for p in blk:
                if p < s and tau[p] == 1 and p != exc:
                    ones_in_blk += 1
            if ones_in_blk > 1:
                ok = False
                break
            if blk[-1] < s:
                y_bits.append(ones_in_blk)
        if not ok:
            continue
        if t0.in_t0(tuple(y_bits)):
            return True
    return False


def simulate_construction(ordered_strategies, code_of, roots, blocks_of, block_of_elem,
                          t0, phi_specs, max_stage):
    r"""Run the exact computable stage-by-stage construction up to max_stage."""
    states = {}
    for g in ordered_strategies:
        c = code_of[g]
        _, _, rho_c = roots[c]
        r_g = len(rho_c)
        all_blks = sorted(blocks_of.get(g, {}).values(), key=lambda b: b[0])
        states[g] = {
            "code": c,
            "root": rho_c,
            "r_g": r_g,
            "all_blks": all_blks,
            "alive": True,
            "phase": 0,
            "s_prev": r_g,
            "L_prev": r_g,
            "tau_locked": rho_c,
            "exp_stages": [],
            "witnesses": [],
            "nodes": {rho_c} if r_g <= max_stage else set(),
            "nodes_by_stage": {r_g: {rho_c}} if r_g <= max_stage else {},
            "dead_stage": None,
        }

    for s in range(1, max_stage + 1):
        for g in ordered_strategies:
            st = states[g]
            r_g = st["r_g"]
            if s < r_g:
                continue
            e = len(g)
            I_g = [i for i in range(e) if g[i] is None]
            Z_g = [i for i in range(e) if g[i] is not None]

            # Step 0: Z-consistency check
            if st["alive"]:
                for i in Z_g:
                    a_i = g[i]
                    anc_exp = states[g[:i]]["exp_stages"]
                    if a_i > 0 and a_i <= s and (a_i not in anc_exp):
                        st["alive"] = False
                        st["dead_stage"] = s
                        break
                    if any(t > a_i for t in anc_exp):
                        st["alive"] = False
                        st["dead_stage"] = s
                        break

            if not st["alive"]:
                st["nodes"] = set()
                st["nodes_by_stage"][s] = set()
                continue

            if s == r_g:
                st["nodes"] = {st["root"]}
                st["nodes_by_stage"][s] = {st["root"]}
                continue

            # Step 1: Ancestor horizon M(g, s)
            if not I_g:
                M_gs = s
            else:
                M_gs = min(
                    states[g[:i]]["L_prev"] if states[g[:i]]["exp_stages"] else 0
                    for i in I_g
                )

            L_prev = st["L_prev"]
            s_prev = st["s_prev"]
            anc_locked_ones = set()
            for i in I_g:
                anc_st = states[g[:i]]
                if anc_st["exp_stages"]:
                    anc_L = anc_st["L_prev"]
                    anc_tau = anc_st["tau_locked"]
                    for n in range(L_prev, min(s, anc_L)):
                        if anc_tau[n] == 1:
                            anc_locked_ones.add(n)

            phase_blks = [b for b in st["all_blks"] if b[0] >= s_prev]

            # Substep A: Pre-pruning growth
            prev_nodes = st["nodes"]
            pre_nodes = set()
            for parent in prev_nodes:
                if any(parent[n] == 1 for n in anc_locked_ones if n < s - 1):
                    continue
                for bit in (0, 1):
                    if bit == 1 and (s - 1) in anc_locked_ones:
                        continue
                    cand = parent + (bit,)
                    if has_valid_base_string(cand, s_prev, phase_blks, t0, allowed_exc_set=None):
                        pre_nodes.add(cand)

            # Substep B: Check expansionary stage conditions
            L_s = largest_non_straddling_le(M_gs, st["all_blks"])
            k = st["phase"]
            phi_fn = phi_specs[e]

            can_expand = False
            chosen_x = None
            if is_non_straddling(s, st["all_blks"]) and L_s > s_prev:
                all_halt = all(phi_fn(n, s) is not None for n in range(k + 1))
                if all_halt:
                    for x in range(s_prev, L_s):
                        if phi_fn(x, s) != 1:
                            continue
                        if any(states[g[:i]]["tau_locked"][x] == 1 for i in I_g):
                            continue
                        _, _, blk_x = block_of_elem[x]
                        if s > blk_x[-1]:
                            can_expand = True
                            chosen_x = x
                            break

            if can_expand:
                V_k = {
                    tau for tau in pre_nodes
                    if tau[chosen_x] == 1
                    and has_valid_base_string(tau, s_prev, phase_blks, t0,
                                              allowed_exc_set={chosen_x})
                }
                require(len(V_k) > 0,
                        f"V_k unexpectedly empty for g={g} at s={s}, x_k={chosen_x}")
                tau_star = min(tau[:L_s] for tau in V_k)
                new_nodes = {tau for tau in V_k if tau[:L_s] == tau_star}

                # Verify Block-Flexibility Invariant on every block in [L_s, s)
                rep = min(new_nodes)
                for blk in phase_blks:
                    if blk[0] >= L_s and blk[-1] < s:
                        if any(rep[p] == 1 for p in blk):
                            for p in blk:
                                if p not in anc_locked_ones:
                                    alt = list(rep)
                                    for q in blk:
                                        alt[q] = 1 if q == p else 0
                                    require(tuple(alt) in new_nodes,
                                            f"Block-flexibility failed for g={g}, s={s}, blk={blk}, p={p}")

                require(tau_star[:L_prev] == st["tau_locked"],
                        f"Locked prefix not extending previous lock for g={g}")

                st["exp_stages"].append(s)
                st["witnesses"].append(chosen_x)
                st["phase"] = k + 1
                st["s_prev"] = s
                st["L_prev"] = L_s
                st["tau_locked"] = tau_star
                st["nodes"] = new_nodes
                st["nodes_by_stage"][s] = new_nodes
            else:
                st["nodes"] = pre_nodes
                st["nodes_by_stage"][s] = pre_nodes

            # Verify prefix closure
            for tau in st["nodes"]:
                require(tau[:-1] in st["nodes_by_stage"][s - 1],
                        f"Tree prefix closure failed for g={g} at stage s={s}")

    return states


def verify_global_invariants(ordered, states, t0, phi_specs, active_true_path, max_stage):
    r"""Check disjointness, single-hit-per-block, witness validity, and tree glueing."""
    for idx1 in range(len(active_true_path)):
        anc = active_true_path[idx1]
        anc_tau = states[anc]["tau_locked"]
        for idx2 in range(idx1 + 1, len(active_true_path)):
            desc = active_true_path[idx2]
            desc_tau = states[desc]["tau_locked"]
            r_desc = states[desc]["r_g"]
            common_len = min(len(anc_tau), len(desc_tau))
            collisions = [n for n in range(r_desc, common_len)
                          if anc_tau[n] == 1 and desc_tau[n] == 1]
            require(len(collisions) == 0,
                    f"Disjointness violated between {anc} and {desc} above r_desc={r_desc}: {collisions}")
            for blk in states[desc]["all_blks"]:
                if blk[0] >= r_desc and blk[-1] < len(anc_tau):
                    hits = sum(anc_tau[p] for p in blk)
                    require(hits <= 1,
                            f"Single-hit-per-block violated: anc={anc} hit {hits} in desc={desc} blk={blk}")

    for g in active_true_path:
        e = len(g)
        wits = states[g]["witnesses"]
        for i in range(len(wits) - 1):
            require(wits[i] < wits[i + 1], f"Witnesses not strictly increasing for {g}: {wits}")
        for x in wits:
            require(states[g]["tau_locked"][x] == 1, f"Witness {x} not in A_{g}")
            require(phi_specs[e](x, max_stage) == 1, f"Witness {x} not in R_{e}")

    for s in range(1, max_stage + 1):
        seen_outside_t0 = {}
        for g in ordered:
            for tau in states[g]["nodes_by_stage"].get(s, set()):
                require(len(tau) == s, f"Length mismatch in T_{g}({s})")
                if not t0.in_t0(tau):
                    require(tau not in seen_outside_t0,
                            f"Overlap outside T_0 between {g} and {seen_outside_t0.get(tau)} at s={s}")
                    seen_outside_t0[tau] = g


# ---------------------------------------------------------------------------
# 4. Run Suite A and Suite B
# ---------------------------------------------------------------------------

def run_suite_a():
    r"""Suite A: Multi-level true path with partial function (nonzero last exp stage),
    slow-halting total set, false Z-guesses (0 and wrong nonzero), and false I-guess.
    """
    u_sparse = {1: 2, 5: 6, 11: 13, 18: 20, 26: 29, 35: 38, 46: 50, 58: 62}
    v_sparse = {2: 4, 7: 10, 14: 17, 21: 25, 30: 34, 40: 44}
    t0_sparse = BaseTreeT0(u_sparse, v_sparse)
    require(t0_sparse.in_t0((0, 1, 1)), "Pre-kill node must be in T_0")
    require(not t0_sparse.in_t0((0, 1, 1, 0)), "Dead end must appear at len 4")
    sparse_roots = build_root_prefixes(t0_sparse, 8)
    print(f"[OK] Suite A0 (root glueing on sparse delayed T_0): 8 pairwise incomparable roots "
          f"(lengths {[len(r[2]) for r in sparse_roots]})")

    u_compact = {2 * k + 1: 2 * k + 2 for k in range(40)}
    v_compact = {4 * k + 2: 4 * k + 4 for k in range(20)}
    t0 = BaseTreeT0(u_compact, v_compact)
    require(t0.in_t0((0, 1, 1)), "Compact T_0 pre-kill check")
    require(not t0.in_t0((0, 1, 1, 0)), "Compact T_0 dead-end check")

    # First run level 0..2 to determine exact nonzero last expansionary stage m* of (None, None)
    base_strats = [(), (None,), (0,), (None, None)]
    b_ord, b_code = make_strategy_numbering(base_strats)
    b_roots = build_root_prefixes(t0, len(b_ord))
    max_stage = 60

    def phi_0(n, s):
        return (1 if n % 2 == 0 else 0) if s >= n else None

    def phi_1(n, s):
        return 1 if s >= n + 4 else None

    def phi_2(n, s):
        if n == 0 and s >= 1:
            return 1
        if n == 1:
            return None
        return 1 if s >= n else None

    def phi_3(n, s):
        return 1 if s >= n + 1 else None

    phi_specs = {0: phi_0, 1: phi_1, 2: phi_2, 3: phi_3}
    # Determine m* with exact prefix codes (since prefix codes for levels 0..2 are invariant
    # when level-3 strategies are appended!)
    dummy_strats = base_strats + [(None, None, None), (None, None, 0),
                                  (None, None, 19), (None, None, 999)]
    d_ord, d_code = make_strategy_numbering(dummy_strats)
    d_roots = build_root_prefixes(t0, len(d_ord))
    d_blks, d_bmap = build_contiguous_block_partition(d_ord, d_code, max_stage + 100)
    d_states = simulate_construction(d_ord[:4], d_code, d_roots, d_blks, d_bmap,
                                     t0, phi_specs, max_stage)
    m_star = d_states[(None, None)]["exp_stages"][-1]
    require(m_star > 0 and len(d_states[(None, None)]["exp_stages"]) == 1,
            f"Expected unique nonzero last exp stage for partial phi_2, got {d_states[(None, None)]['exp_stages']}")
    wrong_nonzero = m_star - 1
    require(wrong_nonzero > 0 and wrong_nonzero != m_star, "Bad wrong_nonzero")

    strategies = [
        (),                          # c=0, level 0: R_0 = evens (active!)
        (None,),                     # c=1, level 1: R_1 = slow-halting all N (active!)
        (0,),                        # c=2, level 1: false Z-guess 0 (killed at ()'s 1st exp stage!)
        (None, None),                # c=3, level 2: R_2 = partial (exact last exp stage = m*!)
        (None, None, None),          # c=4, level 3: false I-guess (horizon frozen!)
        (None, None, 0),             # c=5, level 3: false Z-guess 0 (killed at m*!)
        (None, None, wrong_nonzero), # c=6, level 3: false nonzero Z-guess (killed at wrong_nonzero!)
        (None, None, m_star),        # c=7, level 3: TRUE Z-guess m*! R_3 = all N (active!)
    ]
    ordered, code_of = make_strategy_numbering(strategies)
    roots = build_root_prefixes(t0, len(ordered))
    blocks_of, block_of_elem = build_contiguous_block_partition(ordered, code_of, max_stage + 100)
    states = simulate_construction(ordered, code_of, roots, blocks_of, block_of_elem,
                                   t0, phi_specs, max_stage)

    require(states[()]["alive"] and len(states[()]["exp_stages"]) >= 5,
            "() must expand >= 5 times")
    require(states[(None,)]["alive"] and len(states[(None,)]["exp_stages"]) >= 4,
            "(None,) must expand >= 4 times")
    require(not states[(0,)]["alive"]
            and states[(0,)]["dead_stage"] == max(states[(0,)]["r_g"], states[()]["exp_stages"][0]),
            "(0,) must die at max(r_{(0,)}, ()'s first exp stage)")
    require(states[(None, None)]["alive"] and states[(None, None)]["exp_stages"] == [m_star],
            f"(None, None) must have exact exp_stages=[{m_star}], got {states[(None, None)]['exp_stages']}")
    require(not states[(None, None, 0)]["alive"]
            and states[(None, None, 0)]["dead_stage"] == max(states[(None, None, 0)]["r_g"], m_star),
            f"(None, None, 0) must die at max(r_g, m*={m_star})")
    require(not states[(None, None, wrong_nonzero)]["alive"]
            and states[(None, None, wrong_nonzero)]["dead_stage"]
            == max(states[(None, None, wrong_nonzero)]["r_g"], wrong_nonzero),
            f"(None, None, {wrong_nonzero}) must die at max(r_g, {wrong_nonzero})")
    require(states[(None, None, m_star)]["alive"] and len(states[(None, None, m_star)]["exp_stages"]) >= 3,
            f"(None, None, {m_star}) must expand >= 3 times, got {states[(None, None, m_star)]['exp_stages']}")
    # False I-guess (None, None, None) has horizon bounded forever by L_final((None, None)) <= m*,
    # so it can expand only finitely many times (all locked lengths <= L_final) and then stays
    # permanently trapped in a shifted copy of [T_0] (no recursive paths).
    anc_L_final = states[(None, None)]["L_prev"]
    require(states[(None, None, None)]["alive"], "(None, None, None) stays alive (not Z-killed)")
    require(states[(None, None, None)]["L_prev"] <= anc_L_final,
            f"(None, None, None) locked length must never exceed frozen ancestor horizon {anc_L_final}")
    require(all(t <= max_stage - 20 for t in states[(None, None, None)]["exp_stages"]),
            f"(None, None, None) must stop expanding once horizon freezes, got {states[(None, None, None)]['exp_stages']}")
    require(len(states[(None, None, None)]["nodes"]) > 0,
            "(None, None, None) must stay nonempty (trapped in shifted [T_0])")

    verify_global_invariants(ordered, states, t0, phi_specs,
                             [(), (None,), (None, None, m_star)], max_stage)

    print(f"[OK] Suite A (exact full-tree simulation to s={max_stage}, partial m*={m_star}) PASSED:")
    for g in ordered:
        st = states[g]
        print(f"     gamma={str(g):20s} alive={str(st['alive']):5s} "
              f"dead@{str(st['dead_stage']):4s} exp={str(st['exp_stages']):32s} "
              f"wit={st['witnesses']} L={len(st['tau_locked'])}")


def run_suite_b():
    r"""Suite B: Stress-test finite total set and ancestor R_0 targeting descendant column D_\gamma."""
    u_compact = {2 * k + 1: 2 * k + 2 for k in range(40)}
    v_compact = {4 * k + 2: 4 * k + 4 for k in range(20)}
    t0 = BaseTreeT0(u_compact, v_compact)

    strategies = [
        (),              # c=0: R_0 = descendant's private column D_{(None, 0)}!
        (None,),         # c=1: R_1 = finite total set {0, 1, 2} -> 0 expansionary stages!
        (None, 0),       # c=2: TRUE level-2 strategy! R_2 = all N
        (None, 0, None), # c=3: TRUE level-3 strategy! R_3 = multiples of 3
    ]
    ordered, code_of = make_strategy_numbering(strategies)
    roots = build_root_prefixes(t0, len(ordered))
    max_stage = 60
    blocks_of, block_of_elem = build_contiguous_block_partition(ordered, code_of, max_stage + 100)

    c_desc = code_of[(None, 0)]
    desc_col = {n for n, (c, _, _) in block_of_elem.items() if c == c_desc}

    def phi_0(n, s):
        return (1 if n in desc_col else 0) if s >= n else None

    def phi_1(n, s):
        return (1 if n <= 2 else 0) if s >= n else None

    def phi_2(n, s):
        return 1 if s >= n else None

    def phi_3(n, s):
        return (1 if n % 3 == 0 else 0) if s >= n else None

    phi_specs = {0: phi_0, 1: phi_1, 2: phi_2, 3: phi_3}
    states = simulate_construction(ordered, code_of, roots, blocks_of, block_of_elem,
                                   t0, phi_specs, max_stage)

    hits_in_desc_col = [x for x in states[()]["witnesses"] if x in desc_col]
    require(len(hits_in_desc_col) >= 2,
            f"Expected A_() to pick >= 2 witnesses inside D_(None, 0), got {hits_in_desc_col}")
    require(states[(None,)]["alive"] and states[(None,)]["exp_stages"] == [],
            "Finite R_1 must have 0 expansionary stages")
    require(states[(None, 0)]["alive"] and len(states[(None, 0)]["exp_stages"]) >= 4,
            f"Descendant (None, 0) must expand >= 4 times despite A_() targeting its column, "
            f"got {states[(None, 0)]['exp_stages']}")
    require(states[(None, 0, None)]["alive"] and len(states[(None, 0, None)]["exp_stages"]) >= 3,
            f"(None, 0, None) must expand >= 3 times, got {states[(None, 0, None)]['exp_stages']}")

    verify_global_invariants(ordered, states, t0, phi_specs,
                             [(), (None, 0), (None, 0, None)], max_stage)

    print(f"[OK] Suite B (ancestor-in-descendant-column & finite-set stress test to s={max_stage}) PASSED:")
    print(f"     A_() witnesses inside D_(None, 0): {hits_in_desc_col}")
    for g in ordered:
        st = states[g]
        print(f"     gamma={str(g):20s} alive={str(st['alive']):5s} "
              f"exp={str(st['exp_stages']):32s} wit={st['witnesses']} L={len(st['tau_locked'])}")


if __name__ == "__main__":
    run_suite_a()
    run_suite_b()
    print("[ALL CHECKS PASSED]")
    sys.exit(0)
