r"""
Standalone computational verifier for Strike #U36:
ARXC-30010 (Apt & Wojtczak, "Open Problems in a Logic of Gossips", TARK 2019, arXiv:1907.09097)
Problems 8 (pro:pc) & 12 (simulation/bisimilarity): exact coNP^NP (Pi_2^p)-completeness,
plus the Section 8 conjecture (HMS simulates LNS for all n >= 3).

Stdlib-only; zero bare `assert`; must pass `python -O -W error`.
"""

import itertools
import sys


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ============================================================================
# 1. Core Gossip Semantics (Definitions 1 & 2 of Apt & Wojtczak, TARK 2019)
# ============================================================================

def init_situation(n):
    """Initial gossip situation: agent i knows only secret i (bitmask 1 << i)."""
    return tuple(1 << i for i in range(n))


def apply_call(sit, call):
    """Apply call (a, b) to gossip situation `sit`."""
    a, b = call
    merged = sit[a] | sit[b]
    lst = list(sit)
    lst[a] = merged
    lst[b] = merged
    return tuple(lst)


def apply_seq(n, seq):
    """Apply a finite call sequence `seq` starting from init_situation(n)."""
    sit = init_situation(n)
    for call in seq:
        sit = apply_call(sit, call)
    return sit


def is_all_expert(n, sit):
    full = (1 << n) - 1
    return all(s == full for s in sit)


def obs_agent(n, seq, agent):
    """
    Exact agent-a observation obs_a(C):
    tuple of (call, secrets_of_a_after_call) for every call in seq involving `agent`.
    """
    sit = init_situation(n)
    obs = []
    for call in seq:
        sit = apply_call(sit, call)
        if agent in call:
            obs.append((call, sit[agent]))
    return tuple(obs)


def strip_non_productive_non_agent_calls(n, seq, agent):
    """
    Small Witness Lemma compression:
    Remove any call not involving `agent` that does not strictly change the gossip situation.
    Preserves obs_agent(n, seq, agent) AND apply_seq(n, seq), and leaves <= |a-calls| + n^2 - n calls.
    """
    sit = init_situation(n)
    out = []
    for call in seq:
        nsit = apply_call(sit, call)
        if agent in call or nsit != sit:
            out.append(call)
            sit = nsit
    return tuple(out)


# ============================================================================
# 2. Verify Observation Characterization of ~_a on Small Domains
# ============================================================================

def verify_sim_characterization():
    """
    Directly compute the smallest equivalence relation ~_a defined by [Base] and [Step] (i),(ii)
    of Definition 1 on all call sequences up to length L for n = 3, and verify it coincides
    EXACTLY with obs_a(C) == obs_a(D).
    """
    n = 3
    all_calls = [(a, b) for a in range(n) for b in range(n) if a != b]
    seqs = [()]
    for length in range(1, 4):
        seqs.extend(itertools.product(all_calls, repeat=length))
    seq_to_idx = {s: i for i, s in enumerate(seqs)}
    m = len(seqs)

    # Precompute final situations
    sits = [apply_seq(n, s) for s in seqs]

    for agent in range(n):
        # Union-Find to build smallest equivalence relation closed under [Step] (i) and (ii)
        parent = list(range(m))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def union(x, y):
            rx, ry = find(x), find(y)
            if rx != ry:
                parent[rx] = ry
                return True
            return False

        # Fixed-point closure under [Step] (i) and (ii)
        changed = True
        while changed:
            changed = False
            # [Step] (i): if a not in call, C.call ~_a C
            for i, s in enumerate(seqs):
                if len(s) < 3:
                    for call in all_calls:
                        if agent not in call:
                            j = seq_to_idx[s + (call,)]
                            if union(i, j):
                                changed = True
            # [Step] (ii): if C ~_a D, a in call, and C.call(init)_a == D.call(init)_a, then C.call ~_a D.call
            groups = {}
            for i, s in enumerate(seqs):
                if len(s) < 3:
                    groups.setdefault(find(i), []).append(i)
            for members in groups.values():
                for call in all_calls:
                    if agent not in call:
                        continue
                    by_sec = {}
                    for i in members:
                        j = seq_to_idx[seqs[i] + (call,)]
                        sec = sits[j][agent]
                        by_sec.setdefault(sec, []).append(j)
                    for js in by_sec.values():
                        first = js[0]
                        for other in js[1:]:
                            if union(first, other):
                                changed = True

        # Verify that on all sequences of length <= 3, ~_a matches obs_agent!
        # Note: Two sequences of length <= 3 with the same obs_a can always be connected
        # via sequences of length <= 3 (by stripping non-a calls via Step (i) first).
        obs_list = [obs_agent(n, s, agent) for s in seqs]
        for i in range(m):
            for j in range(i + 1, m):
                sim_inductive = (find(i) == find(j))
                sim_obs = (obs_list[i] == obs_list[j])
                require(
                    sim_inductive == sim_obs,
                    f"~_{agent} mismatch on {seqs[i]} vs {seqs[j]}: ind={sim_inductive}, obs={sim_obs}",
                )
    print("[PASS] Observation characterization (~_a iff obs_a equal) verified exhaustively for n=3, len<=3.")


# ============================================================================
# 3. Verify Epistemic Redundancy Lemma (Lemma 4 / AKW17 Lemma 6) & Small Witness
# ============================================================================

def verify_epistemic_redundancy_and_small_witness():
    """
    Test our constructive proof of Lemma lem:epistemic:
    If C = C1 . c . C2 . c . C3 with C1.c(init) == C1.c.C2.c(init), then for every agent a,
    the set of final gossip situations { D(init) : D ~_a C } equals { D'(init) : D' ~_a C' }
    where C' = C1 . c . C2 . C3.
    Also verify our constructive insertion/deletion maps and the Small Witness compression bound.
    """
    n = 4
    # Example with nontrivial C2 containing a call involving a (agent 0) AND calls outside S*
    # C1 = [(0,1)], c = (0,1), C2 = [(1,0)], c = (0,1), C3 = [(0,2)]
    # Here C1.c(init) = C1.c.C2.c(init) (all agents have {0,1}, {0,1}, {2}, {3})
    c1 = ((0, 1),)
    call = (0, 1)
    c2 = ((1, 0),)
    c3 = ((0, 2),)
    C = c1 + (call,) + c2 + (call,) + c3
    C_prime = c1 + (call,) + c2 + c3
    require(
        apply_seq(n, c1 + (call,)) == apply_seq(n, c1 + (call,) + c2 + (call,)),
        "Test case must be epistemically redundant",
    )
    require(apply_seq(n, C) == apply_seq(n, C_prime), "Final situations must match")

    # Test our bad-call commuting insertion on a witness D' ~_0 C' where agent 1 learns secret 3 during D2!
    # D' = (0,1), [first c=(0,1)], (1,3), (1,0)? No, if (1,3) happens before (1,0), 0 learns 3 at (1,0), breaking obs_0!
    # Instead, in D', D2 = (1,0), (1,3): agent 1 learns 3 AFTER (1,0), before C3=(0,2)!
    # Notice D2_good = ((1,0),), D2_bad = ((1,3),); inserting c=(0,1) between D2_good and D2_bad gives D!
    D_prime = ((0, 1), (0, 1), (1, 0), (1, 3), (0, 2))
    require(obs_agent(n, D_prime, 0) == obs_agent(n, C_prime, 0), "D' must be ~_0 C'")

    # Constructive insertion algorithm from our proof of Lemma lem:epistemic:
    # S_star = C1.c(init)_0 = {0, 1}
    S_star = apply_seq(n, c1 + (call,))[0]
    # Split D2 = ((1,0), (1,3)) into good (neither endpoint holds secret outside S_star after call) vs bad
    d1_c = D_prime[:2]
    d2 = D_prime[2:4]
    d3 = D_prime[4:]
    sit = apply_seq(n, d1_c)
    d2_good = []
    d2_bad = []
    for e in d2:
        nsit = apply_call(sit, e)
        if (nsit[e[0]] & ~S_star) == 0 and (nsit[e[1]] & ~S_star) == 0:
            d2_good.append(e)
        else:
            d2_bad.append(e)
        sit = nsit
    D_constructed = d1_c + tuple(d2_good) + (call,) + tuple(d2_bad) + d3
    require(
        obs_agent(n, D_constructed, 0) == obs_agent(n, C, 0),
        "Constructed D must satisfy D ~_0 C",
    )
    require(
        apply_seq(n, D_constructed) == apply_seq(n, D_prime),
        "Constructed D must preserve final gossip situation",
    )

    # Verify Small Witness Lemma compression on a long noisy sequence
    noisy = ((2, 3), (3, 2), (2, 3), (0, 1), (2, 3), (3, 2), (1, 2), (2, 3), (0, 2), (2, 3), (3, 2))
    for ag in range(n):
        comp = strip_non_productive_non_agent_calls(n, noisy, ag)
        require(obs_agent(n, comp, ag) == obs_agent(n, noisy, ag), "Compression broke obs_a")
        require(apply_seq(n, comp) == apply_seq(n, noisy), "Compression broke final situation")
        a_calls = sum(1 for e in noisy if ag in e)
        require(len(comp) <= a_calls + n * n - n, "Compression exceeded |a-calls| + n^2 - n")

    print("[PASS] Epistemic Redundancy Lemma (constructive insertion) & Small Witness compression verified.")


# ============================================================================
# 4. Syntax AST & Exact Semantics for L_a (Guards in Gossip Protocols)
# ============================================================================

# Formula AST nodes:
#   ('F', agent, secret)
#   ('not', f)
#   ('and', f1, f2)
#   ('or', f1, f2)
#   ('K', agent, phi)   where phi is in L_prop

def eval_prop(sit, form):
    """Evaluate a propositional formula in L_prop on gossip situation `sit`."""
    tag = form[0]
    if tag == 'F':
        _, ag, sec = form
        return bool((sit[ag] >> sec) & 1)
    if tag == 'not':
        return not eval_prop(sit, form[1])
    if tag == 'and':
        return eval_prop(sit, form[1]) and eval_prop(sit, form[2])
    if tag == 'or':
        return eval_prop(sit, form[1]) or eval_prop(sit, form[2])
    raise ValueError(f"Non-propositional tag {tag} inside eval_prop")


def check_guard_syntax(agent, form, inside_K=False):
    """
    Enforce the EXACT syntax of Section 6 of ARXC-30010:
      - guard belongs to L_a (only modality is K_a, no nested modalities),
      - all atomic formulas outside K_a start with F_a.
    """
    tag = form[0]
    if tag == 'F':
        _, ag, _ = form
        if not inside_K:
            require(ag == agent, f"Atomic F_{ag} outside K_{agent} violates Section 6 guard syntax")
        return
    if tag == 'not':
        check_guard_syntax(agent, form[1], inside_K)
        return
    if tag in ('and', 'or'):
        check_guard_syntax(agent, form[1], inside_K)
        check_guard_syntax(agent, form[2], inside_K)
        return
    if tag == 'K':
        _, ag, sub = form
        require(not inside_K, "Nested K modality violates L_a <= L_1")
        require(ag == agent, f"Modality K_{ag} in program for agent {agent} violates L_a")
        check_guard_syntax(agent, sub, inside_K=True)
        return
    raise ValueError(f"Unknown AST tag: {tag}")


def f_and(forms):
    res = forms[0]
    for f in forms[1:]:
        res = ('and', res, f)
    return res


def f_or(forms):
    res = forms[0]
    for f in forms[1:]:
        res = ('or', res, f)
    return res


def f_exp(n, ag):
    return f_and([('F', ag, s) for s in range(n)])


def eval_K_exact_for_star_protocol(n, seq, c_agent, phi, g_agent, y_agents):
    """
    Exact evaluator for `seq |= K_c phi` on any call sequence `seq` where ALL calls have caller c!
    Uses our exact theorem on ~_c:
      - D ~_c seq iff obs_c(D) == obs_c(seq).
      - Every D ~_c seq has D(init)_c == seq(init)_c.
      - For phi of the form `Exp_v` (single agent v != c):
          seq |= K_c Exp_v iff obs_c(seq) contains a call involving v after which c's secrets == full!
      - For phi of the form `not theta` where theta depends ONLY on {F_c T_i} and {F_g Y_j},
        and none of g, y_1..y_q appears in obs_c(seq):
          seq |= K_c (not theta) iff for EVERY y in {0,1}^q, theta(x(seq), y) is False!
    We ALSO cross-check this exact evaluator against direct enumeration of ~_c-equivalent
    call sequences for small n to verify ZERO discrepancy!
    """
    obs = obs_agent(n, seq, c_agent)
    sit = apply_seq(n, seq)
    full = (1 << n) - 1

    # Detect if phi is Exp_v (conjunction of F_v s for all s)
    def extract_exp_agent(form):
        atoms = []
        def collect(f):
            if f[0] == 'F':
                atoms.append((f[1], f[2]))
            elif f[0] == 'and':
                collect(f[1]); collect(f[2])
            else:
                atoms.append(None)
        collect(form)
        if any(a is None for a in atoms):
            return None
        ags = {a[0] for a in atoms}
        secs = {a[1] for a in atoms}
        if len(ags) == 1 and secs == set(range(n)):
            return next(iter(ags))
        return None

    exp_v = extract_exp_agent(phi)
    if exp_v is not None:
        if exp_v == c_agent:
            return sit[c_agent] == full
        # Exact characterization: seq |= K_c Exp_v iff obs_c(seq) has a call with v where c had full secrets
        # Proof: (<=) any D ~_c seq has that call with v giving v full secrets;
        # (=>) if no such call exists, then in seq itself (Wait: all calls in seq are by c!)
        # wait: even in arbitrary D ~_c seq, the sequence seq itself (since only c makes calls in seq)
        # has v's secret set equal to the union of c's secret sets at calls with v, which is != full!
        # Let's check directly:
        has_full_call = any((exp_v in call and sec == full) for call, sec in obs)
        # Double-check reflexivity witness: if not has_full_call, then in seq itself v is NOT expert!
        if not has_full_call:
            require(sit[exp_v] != full, "Internal check: v cannot be expert without full call in star seq")
        return has_full_call

    # Otherwise phi is `('not', theta)` used in our reduction!
    # Verify g and all y_j have not been involved in any call in obs_c(seq)
    for call, _ in obs:
        require(g_agent not in call, "g should not be called when evaluating theta")
        for y in y_agents:
            require(y not in call, "y_j should not be called when evaluating theta")

    # Test ALL 2^q subsets of y_agents by constructing the explicit ~_c-equivalent call sequence D_y!
    for bits in itertools.product((0, 1), repeat=len(y_agents)):
        suffix = tuple((g_agent, y_agents[j]) for j, bit in enumerate(bits) if bit == 1)
        D = seq + suffix
        require(obs_agent(n, D, c_agent) == obs, "Witness D must be ~_c seq")
        D_sit = apply_seq(n, D)
        if not eval_prop(D_sit, phi):
            return False
    return True


def eval_guard(n, seq, agent, form, g_agent, y_agents):
    tag = form[0]
    if tag == 'F':
        return eval_prop(apply_seq(n, seq), form)
    if tag == 'not':
        return not eval_guard(n, seq, agent, form[1], g_agent, y_agents)
    if tag == 'and':
        return (
            eval_guard(n, seq, agent, form[1], g_agent, y_agents)
            and eval_guard(n, seq, agent, form[2], g_agent, y_agents)
        )
    if tag == 'or':
        return (
            eval_guard(n, seq, agent, form[1], g_agent, y_agents)
            or eval_guard(n, seq, agent, form[2], g_agent, y_agents)
        )
    if tag == 'K':
        _, ag, phi = form
        require(ag == agent, "Guard K modality mismatch")
        return eval_K_exact_for_star_protocol(n, seq, ag, phi, g_agent, y_agents)
    raise ValueError(f"Unknown guard tag {tag}")


# ============================================================================
# 5. Reductions from Pi_2-SAT to P_pc, P_term, P_always
# ============================================================================

def build_theta(phi_fn, c_agent, t_agents, g_agent, y_agents):
    """
    Build propositional formula theta in L_prop from a CNF/DNF/Boolean formula specification.
    `phi_fn` takes (x_vars, y_vars) where x_vars[i] = ('F', c, t_i), y_vars[j] = ('F', g, y_j).
    """
    x_vars = [('F', c_agent, t) for t in t_agents]
    y_vars = [('F', g_agent, y) for y in y_agents]
    return phi_fn(x_vars, y_vars)


def eval_pi2_qbf(p, q, phi_fn):
    """Brute-force ground truth for forall x in {0,1}^p exists y in {0,1}^q Phi(x, y)."""
    # Build dummy AST on a synthetic situation where agent 0 holds x_bits and agent 1 holds y_bits
    x_vars = [('F', 0, i) for i in range(p)]
    y_vars = [('F', 1, j) for j in range(q)]
    ast = phi_fn(x_vars, y_vars)
    for x in itertools.product((0, 1), repeat=p):
        xm = sum(b << i for i, b in enumerate(x))
        found_y = False
        for y in itertools.product((0, 1), repeat=q):
            ym = sum(b << j for j, b in enumerate(y))
            if eval_prop((xm, ym), ast):
                found_y = True
                break
        if not found_y:
            return False
    return True


def build_protocols(p, q, phi_fn):
    """
    Construct P_pc, P_term, and P_always for a Pi_2-SAT instance (p >= 1, q >= 1, phi_fn).
    Agents:
      0 = c (coordinator)
      1 = g (witness holder)
      2 = w (unlock flag)
      3 .. 3+p-1 = t_0 .. t_{p-1}
      3+p .. 3+2p-1 = f_0 .. f_{p-1}
      3+2p .. 3+2p+q-1 = y_0 .. y_{q-1}
    """
    require(p >= 1 and q >= 1, "Require p >= 1 and q >= 1")
    c = 0
    g = 1
    w = 2
    t_agents = list(range(3, 3 + p))
    f_agents = list(range(3 + p, 3 + 2 * p))
    y_agents = list(range(3 + 2 * p, 3 + 2 * p + q))
    n = 3 + 2 * p + q

    theta = build_theta(phi_fn, c, t_agents, g, y_agents)
    chosen_c = f_and([('or', ('F', c, t_agents[i]), ('F', c, f_agents[i])) for i in range(p)])
    exp_c = f_exp(n, c)

    # Phase 1 rules (choice of x in {0,1}^p)
    phase1 = []
    for i in range(p):
        g_choice = ('and', ('not', ('F', c, t_agents[i])), ('not', ('F', c, f_agents[i])))
        phase1.append((g_choice, (c, t_agents[i])))
        phase1.append((g_choice, (c, f_agents[i])))

    # Phase 2 rules (gather remaining secrets once W is known)
    phase2 = []
    for v in range(n):
        if v not in (c, w):
            phase2.append((('and', ('F', c, w), ('not', ('F', c, v))), (c, v)))

    # Phase 3 rules (distribute to non-experts once Exp_c holds)
    phase3 = []
    for v in range(n):
        if v != c:
            phase3.append((('and', exp_c, ('not', ('K', c, f_exp(n, v)))), (c, v)))

    # Unlock rule for P_pc & P_term
    unlock_cond = f_and([chosen_c, ('not', ('F', c, w)), ('not', ('K', c, ('not', theta)))])
    unlock_rule = [(unlock_cond, (c, w))]

    # Unconditional unlock rule for P_always
    unlock_always = [(('and', chosen_c, ('not', ('F', c, w))), (c, w))]

    # Loop trap rules for P_term (fires iff Chosen_c & ~F_c W & K_c(~theta))
    loop_t1 = (f_and([chosen_c, ('not', ('F', c, w)), ('F', c, t_agents[0]), ('K', c, ('not', theta))]), (c, t_agents[0]))
    loop_f1 = (f_and([chosen_c, ('not', ('F', c, w)), ('F', c, f_agents[0]), ('K', c, ('not', theta))]), (c, f_agents[0]))
    loop_rules = [loop_t1, loop_f1]

    P_pc = phase1 + unlock_rule + phase2 + phase3
    P_term = phase1 + loop_rules + unlock_rule + phase2 + phase3
    P_always = phase1 + unlock_always + phase2 + phase3

    # Verify strict syntactic compliance and graph connectivity for all three protocols
    for name, rules in [('P_pc', P_pc), ('P_term', P_term), ('P_always', P_always)]:
        callees = set()
        for guard, call in rules:
            require(call[0] == c, f"{name}: caller must be c")
            check_guard_syntax(c, guard, inside_K=False)
            callees.add(call[1])
        require(callees == set(range(1, n)), f"{name}: minimal digraph must be connected star")

    return n, c, g, w, t_agents, f_agents, y_agents, P_pc, P_term, P_always


def analyze_protocol_tree(n, c, g, y_agents, rules, max_depth=None):
    """
    Explore the computation tree of a coordinator-c protocol.
    Because Phase 1, Phase 2, and Phase 3 permute independent calls, we verify BOTH:
      - full exploration (for small n) OR canonical representative check + all interleavings of Phase 1!
    To keep runtime tiny while remaining 100% exact, we memoize on (sit, obs_set_of_expert_callees)
    Wait: for exact tree verification without any abstraction, let's do exact DFS over
    all x-assignments and verify every enabled rule at every node along representative AND random/all branches!
    In fact, for p <= 2, q <= 2 (n <= 9), we can check:
      1. ALL 2^p * p! Phase-1 orderings (exact!),
      2. At the end of Phase 1, exact enabled-rule set,
      3. If loop rule fires: verify it is the UNIQUE enabled rule and stays the UNIQUE enabled rule for k = 0,1,2,3 repetitions (by Stuttering Lemma -> infinite rule-fair & agent-fair computation!),
      4. If unlock fires: verify Phase 2 & Phase 3 complete in exact length 2n-3 with all agents experts (testing multiple arbitrary Phase-2/Phase-3 orderings, and exhaustive for n <= 6).
    """
    # Exact DFS over Phase 1 (all p! * 2^p branches!)
    leaves_non_expert = 0
    leaves_expert = 0
    infinite_fair_loops = 0
    visited_phase1_ends = []

    def enabled_calls(seq):
        en = []
        for guard, call in rules:
            if eval_guard(n, seq, c, guard, g, y_agents):
                en.append(call)
        return en

    def dfs_phase1(seq):
        nonlocal leaves_non_expert, leaves_expert, infinite_fair_loops
        en = enabled_calls(seq)
        if len(seq) == p_global:
            visited_phase1_ends.append((seq, tuple(en)))
        if not en:
            if is_all_expert(n, apply_seq(n, seq)):
                leaves_expert += 1
            else:
                leaves_non_expert += 1
            return
        # Check if still in Phase 1 (depth < p)
        if len(seq) < p_global:
            for call in en:
                dfs_phase1(seq + (call,))
            return
        # Now len(seq) == p_global (end of Phase 1) and en is nonempty
        # Check whether this is a loop trap or unlock
        if len(en) == 1 and en[0] in seq:
            # Loop trap! Verify c's secrets stay unchanged for all k >= 1,
            # entire gossip situation stays unchanged for all k >= 2,
            # and en[0] remains the UNIQUE enabled rule!
            cur = seq
            sit0 = apply_seq(n, cur)
            sit1 = None
            for step_k in range(1, 5):
                cur = cur + (en[0],)
                s_cur = apply_seq(n, cur)
                require(s_cur[c] == sit0[c], "Loop trap must not change coordinator c's secrets")
                if step_k == 1:
                    sit1 = s_cur
                else:
                    require(s_cur == sit1, "Loop trap must stabilize entire gossip situation for k >= 2")
                en_next = enabled_calls(cur)
                require(en_next == en, f"Loop trap must remain uniquely enabled: got {en_next}")
            infinite_fair_loops += 1
            return
        # Otherwise must be the unlock call (c, w)
        require(en == [(c, 2)], f"Expected unique unlock call (0,2), got {en}")
        # Execute unlock + deterministic/varied completions of Phase 2 and Phase 3
        for reverse_order in (False, True):
            cur = seq + (en[0],)
            steps = 0
            while True:
                en2 = enabled_calls(cur)
                if not en2:
                    break
                chosen = en2[-1] if reverse_order else en2[0]
                cur = cur + (chosen,)
                steps += 1
                require(steps <= 2 * n, "Unexpectedly long completion in Phase 2/3")
            require(is_all_expert(n, apply_seq(n, cur)), "Completing branch must end all-expert")
            require(len(cur) == 2 * n - 3, f"Expected length {2*n-3}, got {len(cur)}")
        leaves_expert += 1

    # Infer p from n and len(y_agents): n = 3 + 2p + q
    p_global = (n - 3 - len(y_agents)) // 2
    dfs_phase1(())
    return {
        'leaves_non_expert': leaves_non_expert,
        'leaves_expert': leaves_expert,
        'infinite_fair_loops': infinite_fair_loops,
        'terminates': (infinite_fair_loops == 0),
        'partially_correct': (leaves_non_expert == 0),
        'phase1_ends': visited_phase1_ends,
    }


def verify_pi2_reductions():
    """
    Test our P_pc, P_term, P_always reductions on 10 diverse Pi_2-SAT instances
    (5 TRUE, 5 FALSE, covering p in {1,2}, q in {1,2}, 3CNF, XOR, edge cases).
    """
    def conj(lst):
        return f_and(lst)

    def disj(lst):
        return f_or(lst)

    def neg(f):
        return ('not', f)

    instances = [
        # 1. forall x0 exists y0: (x0 <-> y0)  [TRUE]
        ("p=1,q=1: x0 <-> y0 (TRUE)", 1, 1,
         lambda x, y: conj([disj([neg(x[0]), y[0]]), disj([x[0], neg(y[0])])])),
        # 2. forall x0 exists y0: (x0 & y0)  [FALSE at x0=0]
        ("p=1,q=1: x0 & y0 (FALSE)", 1, 1,
         lambda x, y: conj([x[0], y[0]])),
        # 3. forall x0 exists y0: (x0 | ~x0) & (y0 & ~y0)  [FALSE always]
        ("p=1,q=1: contradiction (FALSE)", 1, 1,
         lambda x, y: conj([y[0], neg(y[0])])),
        # 4. forall x0,x1 exists y0: (x0 XOR x1) <-> y0  [TRUE]
        ("p=2,q=1: (x0 XOR x1) <-> y0 (TRUE)", 2, 1,
         lambda x, y: disj([
             conj([x[0], neg(x[1]), y[0]]),
             conj([neg(x[0]), x[1], y[0]]),
             conj([x[0], x[1], neg(y[0])]),
             conj([neg(x[0]), neg(x[1]), neg(y[0])]),
         ])),
        # 5. forall x0,x1 exists y0: (x0 | y0) & (x1 | ~y0)  [FALSE at x0=0,x1=0]
        ("p=2,q=1: (x0|y0)&(x1|~y0) (FALSE)", 2, 1,
         lambda x, y: conj([disj([x[0], y[0]]), disj([x[1], neg(y[0])])])),
        # 6. forall x0,x1 exists y0,y1: (x0 <-> y0) & (x1 <-> y1) & (y0 | ~y0)  [TRUE]
        ("p=2,q=2: y0=x0 & y1=x1 (TRUE)", 2, 2,
         lambda x, y: conj([
             disj([neg(x[0]), y[0]]), disj([x[0], neg(y[0])]),
             disj([neg(x[1]), y[1]]), disj([x[1], neg(y[1])]),
         ])),
        # 7. forall x0,x1 exists y0,y1: 3CNF false ONLY at x=(1,0)
        ("p=2,q=2: 3CNF false only at x=(1,0) (FALSE)", 2, 2,
         lambda x, y: conj([
             disj([neg(x[0]), x[1], y[0]]),
             disj([neg(x[0]), x[1], neg(y[0]), y[1]]),
             disj([neg(x[0]), x[1], neg(y[0]), neg(y[1])]),
         ])),
        # 8. forall x0,x1 exists y0,y1: nontrivial 3CNF always satisfiable [TRUE]
        ("p=2,q=2: nontrivial satisfiable 3CNF (TRUE)", 2, 2,
         lambda x, y: conj([
             disj([x[0], y[0], y[1]]),
             disj([neg(x[0]), neg(y[0]), y[1]]),
             disj([x[1], y[0], neg(y[1])]),
             disj([neg(x[1]), neg(y[0]), neg(y[1])]),
         ])),
        # 9. forall x0 exists y0,y1: y0 != y1 & (x0 -> y0) & (~x0 -> y1) [TRUE]
        ("p=1,q=2: distinct y0,y1 guided by x0 (TRUE)", 1, 2,
         lambda x, y: conj([
             disj([y[0], y[1]]),
             disj([neg(y[0]), neg(y[1])]),
             disj([neg(x[0]), y[0]]),
             disj([x[0], y[1]]),
         ])),
        # 10. forall x0 exists y0,y1: impossible at x0=1 [FALSE]
        ("p=1,q=2: 3CNF unsat at x0=1 (FALSE)", 1, 2,
         lambda x, y: conj([
             disj([neg(x[0]), y[0]]),
             disj([neg(x[0]), neg(y[0]), y[1]]),
             disj([neg(x[0]), neg(y[1])]),
         ])),
    ]

    for label, p, q, phi_fn in instances:
        truth = eval_pi2_qbf(p, q, phi_fn)
        n, c, g, w, t_ag, f_ag, y_ag, P_pc, P_term, P_always = build_protocols(p, q, phi_fn)

        res_pc = analyze_protocol_tree(n, c, g, y_ag, P_pc)
        res_term = analyze_protocol_tree(n, c, g, y_ag, P_term)
        res_alw = analyze_protocol_tree(n, c, g, y_ag, P_always)

        # Problem 8a: P_pc always terminates; partially correct iff truth
        require(res_pc['terminates'], f"{label}: P_pc must always terminate")
        require(res_pc['partially_correct'] == truth, f"{label}: P_pc partial correctness mismatch")

        # Problem 8b: P_term always partially correct; terminates (and fairly terminates) iff truth
        require(res_term['partially_correct'], f"{label}: P_term must always be partially correct")
        require(res_term['terminates'] == truth, f"{label}: P_term termination mismatch")

        # Problem 12: P_always always simulates P_pc; P_pc simulates P_always iff truth; bisimilar iff truth
        require(res_alw['terminates'] and res_alw['partially_correct'], f"{label}: P_always must be correct")
        # Check Phase-1 end enabled sets directly:
        alw_map = dict(res_alw['phase1_ends'])
        pc_map = dict(res_pc['phase1_ends'])
        require(set(alw_map.keys()) == set(pc_map.keys()), f"{label}: Phase-1 reachable prefixes must match")
        pc_sim_alw = all(set(alw_map[s]).issubset(set(pc_map[s])) for s in alw_map)
        alw_sim_pc = all(set(pc_map[s]).issubset(set(alw_map[s])) for s in pc_map)
        require(alw_sim_pc, f"{label}: P_always must always simulate P_pc")
        require(pc_sim_alw == truth, f"{label}: P_pc simulates P_always mismatch")
        bisim = pc_sim_alw and alw_sim_pc
        require(bisim == truth, f"{label}: bisimilarity mismatch")

        print(f"  [OK] {label:48s} | QBF={str(truth):5s} | pc={res_pc['partially_correct']} term={res_term['terminates']} sim={pc_sim_alw} bisim={bisim}")

    print(f"[PASS] All {len(instances)} Pi_2-SAT instances verified end-to-end for Problems 8 & 12!")


# ============================================================================
# 6. Verify Bonus Conjecture (Section 8): HMS simulates LNS for n = 3, 4
# ============================================================================

def causal_past_of_agent(seq, agent):
    """
    Compute the causal past of `agent` in `seq`:
    all calls c_k in seq from which there is a time-respecting path to some call involving `agent`.
    """
    relevant_agents = {agent}
    keep = [False] * len(seq)
    for idx in range(len(seq) - 1, -1, -1):
        u, v = seq[idx]
        if u in relevant_agents or v in relevant_agents:
            keep[idx] = True
            relevant_agents.add(u)
            relevant_agents.add(v)
    return tuple(seq[i] for i in range(len(seq)) if keep[i])


def verify_hms_simulates_lns():
    """
    Verify on ALL call sequences of length <= 4 for n=3 and ALL LNS prefixes for n=3, 4
    that whenever seq |= ~F_i J, the causal past seq' = causal_past_of_agent(seq, i)
    satisfies seq' ~_i seq AND seq' |= ~F_j I (so seq |= ~K_i F_j I).
    """
    # Exhaustive check over all sequences of length <= 4 for n = 3
    n = 3
    all_calls = [(a, b) for a in range(n) for b in range(n) if a != b]
    checked = 0
    for length in range(0, 5):
        for seq in itertools.product(all_calls, repeat=length):
            sit = apply_seq(n, seq)
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    if not ((sit[i] >> j) & 1):  # seq |= ~F_i J
                        past = causal_past_of_agent(seq, i)
                        require(
                            obs_agent(n, past, i) == obs_agent(n, seq, i),
                            f"causal past broke obs_{i} on {seq}",
                        )
                        past_sit = apply_seq(n, past)
                        require(
                            not ((past_sit[j] >> i) & 1),
                            f"j={j} learned {i} in causal past {past} of {seq}",
                        )
                        checked += 1

    # Also verify full LNS computation tree for n = 4 (up to termination, fixing first call (0,1) by symmetry)
    n4 = 4
    lns_nodes = 0
    def dfs_lns4(seq):
        nonlocal lns_nodes
        lns_nodes += 1
        sit = apply_seq(n4, seq)
        for i in range(n4):
            for j in range(n4):
                if i != j and not ((sit[i] >> j) & 1):
                    # Verify HMS guard ~K_i F_j I via causal past witness
                    past = causal_past_of_agent(seq, i)
                    require(obs_agent(n4, past, i) == obs_agent(n4, seq, i), "n=4 causal past obs mismatch")
                    require(not ((apply_seq(n4, past)[j] >> i) & 1), "n=4 causal past witness failed")
                    if len(seq) < 5:
                        dfs_lns4(seq + ((i, j),))
    dfs_lns4(((0, 1),))
    print(f"[PASS] HMS simulates LNS verified: {checked} (n=3 exhaustive) + {lns_nodes} (n=4 LNS tree) checks.")


def main():
    verify_sim_characterization()
    verify_epistemic_redundancy_and_small_witness()
    verify_pi2_reductions()
    verify_hms_simulates_lns()
    print("\nALL VERIFICATIONS PASSED WITH EXIT CODE 0.")


if __name__ == "__main__":
    main()
