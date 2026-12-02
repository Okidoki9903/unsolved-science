"""Check path fan allocations using explicit front components and a Langford tail."""
from pathlib import Path
import json


def sums_of_components(pairs, complement):
    owners = {slot: index for index, pair in enumerate(pairs) for slot in pair}
    neighbors = [set() for _ in pairs]
    for slot, owner in owners.items():
        other = owners.get(complement-slot)
        if other is not None:
            neighbors[owner].add(other)
    seen = set()
    sums = {0}
    sizes = []
    for owner in range(len(pairs)):
        if owner in seen:
            continue
        stack = [owner]
        group = set(stack)
        while stack:
            new = neighbors[stack.pop()] - group
            group.update(new)
            stack.extend(new)
        seen.update(group)
        sizes.append(len(group))
        sums |= {value+len(group) for value in sums}
    return sorted(sizes), sums


def allocations(n, seed):
    s, p = seed['s'], seed['p']
    r, remainder = divmod(n-1-2*s, 3)
    hooked = n % 4 >= 2
    if remainder or hooked != seed['hooked'] or r < 1:
        return set()
    gap_start = s+p+1
    tail_size = r+s-p
    if tail_size < 2*gap_start-1:
        return set()
    if tail_size % 4 not in ((0, 1) if gap_start % 2 else (0, 3)):
        return set()
    hole, terminal = seed['hole'], seed['tail']
    def require(condition):
        if not condition:
            raise ValueError((n,seed))
    require(sorted(q-p for p,q in hole+terminal)==list(range(1,p+s+1)))
    require(sorted(x for pair in hole for x in pair)==list(range(1,2*s+1)))
    require(sorted(x for pair in terminal for x in pair)==[*range(1,2*p),2*p+int(hooked)])
    g = 1+int(hooked)
    peak = 2*p+int(hooked)
    require([peak-2*g,peak-g] in terminal)
    front = [(x,(3*r+2-x if x<=r else 5*r+3-x)+2*s) for x in range(1,2*r+2)]
    front += [(2*r+1+x,2*r+1+y) for x,y in hole]
    require(sorted(x for pair in front for x in pair)==list(range(1,4*r+3+2*s)))
    req = set(range(1,n+1)) - {y-x for x,y in terminal} - set(range(gap_start,gap_start+tail_size))
    require(sorted(y-x for x,y in front)==sorted(req))
    # Only suffix owners can collide across the boundary in the second placement.
    # In the first, the small-hub image of the largest suffix region ends below the bulk.
    B, K = len(front), r+s-2
    require(B+K == n-2 and 4*r+3+2*s>n+1)
    result = set()
    for middle_at_zero, complement in ((True,n+int(hooked)),(False,n-1)):
        _, sums = sums_of_components(front, complement)
        reserve = 0 if middle_at_zero else g
        # j extra petals use the same reflection as the chosen bulk components.
        # Each costs at most its owner and two more choices at the other hub.
        for j in range((K-reserve)//3+1):
            for small in range(K-reserve-3*j+1):
                for bulk in sums:
                    moved = bulk+j
                    fixed = n-2-small-moved
                    if middle_at_zero:
                        middle, ends = fixed, (small,moved)
                    else:
                        middle, ends = small, (moved,fixed)
                    if middle >= 0 and min(ends) >= 1:
                        result.add((middle,*sorted(ends)))
    return result


def main():
    here = Path(__file__).resolve().parent
    seeds = json.loads((here/'terminal_seeds.json').read_bytes())
    for n in range(101,113):
        eligible = []
        for seed in seeds:
            r, rem = divmod(n-1-2*seed['s'],3)
            if rem or (n%4>=2) != seed['hooked']:
                continue
            eligible.append(r>=max(2*seed['s']+4,3*seed['p']+seed['s']+1))
        if eligible != [True]:
            raise ValueError(('large-order cutoff',n))
    seeds += [
        dict(s=0,p=4,hooked=False,hole=[],tail=[[4,8],[2,5],[1,3],[6,7]]),
        dict(s=0,p=3,hooked=True,hole=[],tail=[[1,2],[4,7],[3,5]]),
        dict(s=1,p=2,hooked=True,hole=[[1,2]],tail=[[2,5],[1,3]]),
        dict(s=4,p=2,hooked=True,hole=[[1,7],[3,8],[2,6],[4,5]],tail=[[2,5],[1,3]]),
        dict(s=5,p=2,hooked=True,hole=[[1,8],[3,9],[6,10],[4,5],[2,7]],tail=[[2,5],[1,3]])]
    finite = json.loads((here.parent/'path-finite'/'path.json').read_bytes())
    finite_orders = {row['n'] for row in finite}
    required = []
    arithmetic_checks = 0
    for n in range(4,101):
        target = {(m,a,n-2-m-a) for m in range(n-3) for a in range(1,(n-2-m)//2+1)}
        covered = set().union(*(allocations(n,seed) for seed in seeds))
        if not covered <= target:
            raise ValueError(('out-of-range profile',n))
        if target-covered:
            required.append(n)
        if n not in finite_orders:
            arithmetic_checks += len(covered)
    if not set(required) <= finite_orders:
        raise ValueError(('orders missing from the finite inventory',sorted(set(required)-finite_orders)))
    print(json.dumps({
        'largeCutoff':101,
        'midrangeOrders':97-len(finite_orders),
        'profilesAtMidrangeOrders':arithmetic_checks,
        'ordersRequiringLiteralCertificates':required,
    }))


if __name__=='__main__':
    main()
