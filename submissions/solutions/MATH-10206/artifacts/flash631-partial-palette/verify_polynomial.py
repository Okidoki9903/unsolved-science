"""Check the quadratic partial-board palette-window construction independently."""

import argparse
from collections import Counter
from dataclasses import dataclass, replace
from hashlib import sha256
from itertools import combinations
import json

A, B, D = range(3)
BLANK = -1
OLD = frozenset(range(3))


def require(test, message):
    if not test:
        raise ValueError(message)


@dataclass(frozen=True)
class Graph:
    width: int
    core: tuple
    bank: tuple
    edges: tuple
    neighbors: tuple


def adjacency(order, edges):
    rows = [set() for _ in range(order)]
    for u, v in edges:
        require(0 <= u < v < order and v not in rows[u], "duplicate or out-of-range edge")
        rows[u].add(v)
        rows[v].add(u)
    return tuple(map(frozenset, rows))


def build(s):
    require(s >= 1, "window must be nonempty")
    m = s + 1
    core = tuple(tuple(range(3 + 6*i, 9 + 6*i)) for i in range(m))
    first_bank = 3 + 6*m
    bank = tuple(tuple(range(first_bank + s*i, first_bank + s*(i+1))) for i in range(m))
    edges = list(combinations((A,B,D),2))
    for block in core:
        edges.extend((D,v) for v in block)
        edges.extend((u,v) for u in block[:4] for v in block[4:])
    for i, group in enumerate(bank):
        for z in group:
            edges.extend(((A,z),(B,z)))
            edges.extend((v,z) for h, block in enumerate(core) if i != h for v in block[1:])
    edges = tuple(sorted(edges))
    return Graph(s,core,bank,edges,adjacency(first_bank+s*m,edges))


def check_graph(graph):
    s = graph.width
    m = s+1
    n = len(graph.neighbors)
    require(n == s*s + 7*s + 9 and n % 2, "wrong quadratic order or parity")
    require(len(graph.core) == len(graph.bank) == m, "wrong number of types")
    require(all(len(block) == 6 for block in graph.core), "incorrect core order")
    require(all(len(bank) == s for bank in graph.bank), "trigger supply is below the bound")
    all_core = {v for block in graph.core for v in block}
    all_triggers = {z for bank in graph.bank for z in bank}
    require(len(all_core) == 6*m and len(all_triggers) == s*m, "overlapping types")
    require({A,B,D} | all_core | all_triggers == set(range(n)), "missing or overlapping vertices")
    for v in (A,B,D):
        require(graph.neighbors[v] == ({A,B,D}-{v}) | (all_core if v == D else all_triggers),
                "anchor has an unexpected neighborhood")
    for h, block in enumerate(graph.core):
        exterior = all_triggers - set(graph.bank[h])
        for i,v in enumerate(block):
            opposite = set(block[4:] if i < 4 else block[:4])
            want = {D} | opposite | (exterior if i else set())
            require(graph.neighbors[v] == want, "bad core incidence or nonuniform exterior influence")
        for z in graph.bank[h]:
            want = {A,B} | {v for j, other in enumerate(graph.core) if j != h for v in other[1:]}
            require(graph.neighbors[z] == want, "trigger adjacency differs from its type")


def choices(graph, board, v, palette):
    return palette - {board[w] for w in graph.neighbors[v]}


def put(graph, board, v, c, palette):
    require(board[v] == BLANK and c in choices(graph,board,v,palette), "illegal move")
    return board[:v]+(c,)+board[v+1:]


def blocked(graph, board, palette):
    return any(c == BLANK and not choices(graph,board,v,palette) for v,c in enumerate(board))


def initial(graph, alice_next, palette):
    order = (A,D) if alice_next else (A,B,D)
    board = (BLANK,)*len(graph.neighbors)
    for v in order:
        require(not blocked(graph,board,palette), "prefix continues past a blocked position")
        board = put(graph,board,v,v,palette)
    require(not blocked(graph,board,palette), "prefix is already lost")
    return board


def lower(graph, alice_next):
    start = initial(graph,alice_next,OLD)
    if alice_next:
        start = put(graph,start,B,B,OLD)
    all_triggers = sum(graph.bank,())
    require(len(all_triggers)%2 == 0, "zero or more whole pairs of lower triggers are required")
    board = start
    for v in all_triggers:
        require(choices(graph,board,v,OLD)=={D}, "a lower trigger is not forced to d")
        board = put(graph,board,v,D,OLD)
    count = 0
    for block in graph.core:
        require(all(choices(graph,board,v,OLD)=={A,B} for v in block), "wrong lower core lists")
        for side, other in ((block[:4],block[4:]),(block[4:],block[:4])):
            for v in side:
                for c in (A,B):
                    answer, = {A,B}-{c}
                    first = put(graph,board,v,c,OLD)
                    pair = put(graph,first,other[0],answer,OLD)
                    require(all(choices(graph,pair,w,OLD)=={c} for w in side if w!=v), "lower defense on same side failed")
                    require(all(choices(graph,pair,w,OLD)=={answer} for w in other[1:]), "lower defense on opposite side failed")
                    require(len(side)-1+len(other)-1 == 4, "wrong remaining pair count")
                    count += 1
    return count


def local_attack(graph, board, block, attacks, palette, played_count):
    require(all(board[v]==BLANK for v in block), "target core was played")
    special = block[0]
    common = choices(graph,board,block[1],palette)
    require(all(choices(graph,board,v,palette)==common for v in block[1:]), "ordinary lists differ")
    require(len(common) <= 2 and not common.intersection(attacks), "attack failed to remove its names")
    outside = len(board)-played_count-len(block)
    require(played_count % 2 == 0 and outside > 0 and outside % 2 == 1, "outside parity failed")
    require(attacks <= choices(graph,board,special,palette), "special vertex lost an attack color")
    require(any(v in graph.neighbors[block[1]] for v in block[4:]), "ordinary core lacks a live edge")
    if len(common) < 2:
        # Even if no vertex is blocked yet, an unplayed edge with identical
        # singleton lists makes extension impossible. Play need not continue.
        return outside,0,1
    replies = 0
    loss_tests = 0
    stages = [board] + [put(graph,board,special,c,palette) for c in sorted(attacks)]
    for stage in stages:
        for side, opposite in ((block[:4],block[4:]),(block[4:],block[:4])):
            selectable = [v for v in side if stage[v]==BLANK]
            require(len(selectable)>=2, "no same-side response")
            target = next(v for v in opposite if v!=special)
            for v in selectable:
                reply = next(w for w in selectable if w!=v)
                for c in sorted(common):
                    other, = common-{c}
                    first = put(graph,stage,v,c,palette)
                    second = put(graph,first,reply,other,palette)
                    require(second[target]==BLANK and not choices(graph,second,target,palette), "same-side move did not block a vertex")
                    replies += 1
        # The graph check classifies every exterior vertex. Testing an
        # applicable move from every influencing bank verifies the list loss.
        for bank in graph.bank:
            candidate = next((z for z in bank if stage[z]==BLANK and z in graph.neighbors[block[1]]),None)
            if candidate is None:
                continue
            for c in sorted(common & choices(graph,stage,candidate,palette)):
                damaged = put(graph,stage,candidate,c,palette)
                require(all(damaged[v]==BLANK and choices(graph,damaged,v,palette)==common-{c} for v in block[1:]),
                        "an outside move did not remove the name uniformly")
                require(damaged[B]==BLANK and not choices(graph,damaged,B,palette),
                        "an exterior shared-name loss should block the blank anchor b")
                loss_tests += 1
    return outside,replies,loss_tests


def upper(graph, alice_next, gap):
    palette = frozenset(range(3+gap))
    start = initial(graph,alice_next,palette)
    m = len(graph.core)
    visited = set()
    totals = Counter()
    outside_counts = set()

    def visit(history, b_color):
        state = (history,b_color)
        if state in visited:
            return
        visited.add(state)
        attacks = {c for _,c in history}
        types = {i for i,_ in history}
        if len(history)==gap:
            target = next(h for h in range(m) if h not in types)
            board = list(start)
            board[B] = b_color
            requirements = Counter()
            for i,c in history:
                z = graph.bank[i][requirements[i]]
                require(c in choices(graph,board,z,palette), "literal trigger-assignment control failed")
                board[z] = c
                requirements[i] += 1
            # Omitted exterior assignments cannot separate ordinary lists.
            # A missing common name only makes their uncolored edge infeasible.
            outside,replies,loss_tests = local_attack(graph,tuple(board),graph.core[target],attacks,palette,2+2*gap)
            outside_counts.add(outside)
            totals.update(terminal_classes=1,local_blocking_replies=replies,uniform_list_loss_checks=loss_tests)
            return
        reserved = {A,D,b_color}
        seen = (reserved-{BLANK}) | attacks
        require(len(history) < graph.width, "some trigger type might be exhausted")
        if not alice_next and not history:
            actions = (("none",0,BLANK),)
        else:
            # Classes deliberately overapproximate the real options. Every
            # real action has a class, and previous exterior moves can only
            # rule out some represented options, never add an omitted role.
            actions = [("core",i,c) for i in range(m) for c in sorted(palette-{D})]
            actions += [("trigger",i,c) for i in range(m) for c in sorted(palette-{A,b_color})]
            if b_color == BLANK:
                actions += [("anchor",0,c) for c in sorted(palette-seen)]
        for role,alice_type,c in actions:
            i = (alice_type+1)%m if role=="trigger" else alice_type
            require(role!="trigger" or i!=alice_type, "Alice and Bob spent triggers of the same type in a round")
            new_b = c if role=="anchor" else b_color
            permitted = palette-{A,D,new_b}-attacks
            require(permitted, "not enough names for the next distinct attack")
            if c not in seen and c != BLANK and role != "anchor":
                name = c
                require(name in permitted and role in ("core","trigger"), "fresh Alice name cannot be copied")
                if role=="core":
                    require(all(not (set(graph.core[i]) & graph.neighbors[z]) for z in graph.bank[i]),
                            "skipped type still sees Alice's fresh color")
                else:
                    trigger_vertices = set(sum(graph.bank,()))
                    require(all(not (trigger_vertices & graph.neighbors[z]) for z in graph.bank[i]),
                            "trigger has an edge to an Alice trigger")
            else:
                name = min(permitted)
                require(name not in seen and name != c, "fallback name is not globally unused")
            totals["represented_move_classes"] += 1
            visit(history+((i,name),), new_b)

    visit((),BLANK if alice_next else B)
    require(len(outside_counts)==1, "inconsistent outside count")
    return {"palette":len(palette), "symbolic_states":len(visited), "outside":outside_counts.pop(), **totals}


def concrete_round(graph, board, attacks, palette, move):
    """Simulate one legal round on a literal hostile control board."""
    require(not blocked(graph,board,palette), "hostile trace already completed")
    names = set(board)-{BLANK}
    v,c = move
    after = put(graph,board,v,c,palette)
    if blocked(graph,after,palette):
        return after,attacks,None
    typ = next((i for i,block in enumerate(graph.core) if v in block),0)
    for i,bank in enumerate(graph.bank):
        if v in bank:
            typ = (i+1)%len(graph.bank)
            break
    trigger = next((z for z in graph.bank[typ] if after[z]==BLANK),None)
    require(trigger is not None, "concrete hostile trace exhausted the trigger bank")
    allowed = palette-{A,D,after[B]}-attacks
    name = c if c not in names and v!=B else min(allowed - (set(after)-{BLANK}))
    require(name in allowed, "concrete attack reused a reserved color")
    respond = put(graph,after,trigger,name,palette)
    # If a legal move has just blocked anything, Bob's win is immediate. Do
    # not require a subsequent move from such a terminal position.
    return respond,attacks|{name},(trigger,name)


def hostile_controls():
    graph = build(3)
    palette = frozenset(range(6))
    start = initial(graph,True,palette)
    board,attacks = start,set()
    for _ in range(3):
        free = next(z for z in graph.bank[3] if board[z]==BLANK)
        board,attacks,chosen = concrete_round(graph,board,attacks,palette,(free,D))
        require(chosen and not blocked(graph,board,palette), "bank-draining control ended early")
    require(all(board[z]!=BLANK for bank in (graph.bank[0],graph.bank[3]) for z in bank),
            "hostile play did not consume the two full banks")
    common_color = next(c for c in palette-{A,D}-attacks)
    z = graph.bank[2][0]
    damaged = put(graph,board,z,common_color,palette)
    core = graph.core[1]
    require(all(choices(graph,damaged,v,palette)=={A} for v in core[1:]), "expected uniform shared-name removal")
    require(core[4] in graph.neighbors[core[1]], "ordinary singleton colors do not meet on an edge")
    require(damaged[B]==BLANK and not choices(graph,damaged,B,palette), "exterior loss must block the blank anchor b")
    require(blocked(graph,damaged,palette), "exterior-loss control did not terminate immediately")

    board,attacks,chosen = concrete_round(graph,start,set(),palette,(graph.core[2][1],5))
    require(chosen and chosen[0] in graph.bank[2] and chosen[1]==5, "did not reuse a fresh core name")
    board,attacks,chosen = concrete_round(graph,start,set(),palette,(graph.bank[3][0],5))
    require(chosen and chosen[0] in graph.bank[0] and chosen[1]==5, "did not reuse a fresh trigger name")
    board,attacks,chosen = concrete_round(graph,start,set(),palette,(B,5))
    require(chosen and board[B]==5 and 5 not in attacks, "new anchor name was incorrectly reused")
    return ["full_trigger_bank_drained", "uniform_list_loss_blocks_b_immediately",
            "reuse_fresh_core_name", "reuse_fresh_trigger_name", "reserve_new_anchor_name"]


def negative_controls():
    graph = build(2)
    z, z2 = graph.bank[0][:2]
    block = graph.core[1]
    mutations = {
        "special_vertex_gets_a_trigger_edge": (*graph.edges, (block[0],z)),
        "nonuniform_exterior_effect": tuple(e for e in graph.edges if e!=(block[1],z)),
        "trigger_interaction": (*graph.edges, (z,z2)),
    }
    rejected = []
    for label, edges in mutations.items():
        altered = replace(graph,edges=edges,neighbors=adjacency(len(graph.neighbors),edges))
        try:
            check_graph(altered)
        except ValueError:
            rejected.append(label)
        else:
            raise ValueError(f"altered graph passed: {label}")
    return rejected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-width', type=int, choices=(1,2,3), default=3)
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    report = {"max_width":args.max_width,"hostile_histories":hostile_controls(),
              "negative_graphs_rejected":negative_controls(),"cases":[]}
    for s in range(1,args.max_width+1):
        graph = build(s)
        check_graph(graph)
        digest = sha256(json.dumps(graph.edges,separators=(',',':')).encode()).hexdigest()
        case = {"width":s,"vertices":len(graph.neighbors),"edges":len(graph.edges),"edge_sha256":digest,"prefixes":[]}
        for alice_next in (True,False):
            start = initial(graph,alice_next,OLD)
            case['prefixes'].append({"player_to_move":"Alice" if alice_next else "Bob",
                    "prefix":[(v,start[v]) for v in (A,B,D) if start[v]!=BLANK],
                    "lower_replies":lower(graph,alice_next),
                    "upper":[upper(graph,alice_next,gap) for gap in range(1,s+1)]})
        report['cases'].append(case)
    if args.json:
        print(json.dumps(report,indent=2))
    else:
        strategies = sum(len(prefix['upper']) for c in report['cases'] for prefix in c['prefixes'])
        print(f"Verified {len(report['cases'])} graphs and {strategies} higher-palette strategies.")
        print(f"Passed {len(report['hostile_histories'])} hostile-history controls and rejected {len(report['negative_graphs_rejected'])} altered graphs.")


if __name__ == '__main__':
    main()
