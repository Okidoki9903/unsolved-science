#!/usr/bin/env python3
r"""
# A distance-ten ceiling for hypercentral lifts of the order-55 marking

Write $H=C_{11}\rtimes C_5$ as pairs $(r,e)$ with product $(r,e)(s,f)=(r+3^e s,e+f)$, reducing the coordinates modulo $11$ and $5$. Write $u=(0,1)$ and $v=(2,2)$. Let $\pi:E\longrightarrow H$ be a surjection from a finite group, with kernel $K$. Its upper central series is $Z_0(E)=1$ and $Z_{c+1}(E)/Z_c(E)=Z(E/Z_c(E))$.

**Theorem.** Suppose $K\subseteq Z_2(E)$. In the five-block lifted product, let both the left seed and the right seed be any two lifts of the ordered pair $(u,v)$. The four lifted group elements can be chosen independently. The code has $d_X\le10$ and $d_Z\le10$. The same holds for a central kernel or direct-product lifts into $H\times P$ with $P$ of nilpotency class at most two. The finite example in PR 3875 reaches equality in both sectors. [PR 3875](https://github.com/Okidoki9903/unsolved-science/pull/3875)

## A structural lemma about the extension

For this $H$, and more generally for $C_m\rtimes C_q$ with the generator of $C_q$ acting as a power $\lambda$ with $\gcd(m,\lambda-1)=1$, the following holds. If $K\subseteq Z_c(E)$ then $E$ embeds over $H$ into $H\times P$ for a group $P$ of nilpotency class at most $c$. No finiteness assumption on $E$ is required for this lemma.

It suffices to find a normal cyclic subgroup $D$ mapping bijectively onto the normal $C_m$. Proceed by induction on $c$. The case $c=0$ is $E=H$. For $c\ge1$, set $Z=K\cap Z(E)$. In $E/Z$ the new kernel lies in $Z_{c-1}(E/Z)$ because every $(c-1)$-fold commutator of an element of $K$ with elements of $E$ belongs to $Z$. Apply the induction hypothesis in $E/Z$ and let $M$ be the inverse image of the resulting normal cyclic subgroup. Since $M/Z$ is cyclic and $Z$ is central, $M$ is abelian. The map $M\to C_m$ has kernel $Z$.

Choose a lift $s\in E$ of the generator of $C_q$. Conjugation by $s$ on $M$ gives an automorphism $\alpha$ which is the identity on $Z$. Write $M$ additively. The image $D=(\alpha-I)M$ factors through $M/Z=C_m$, and it maps onto this quotient because $\lambda-1$ is invertible modulo $m$. Hence $D$ is cyclic of order $m$, maps bijectively onto $C_m$, and $\alpha$ acts on $D$ by exponent $\lambda$.

It remains to check normality. The images of $K$ and $M$ in $E/Z$ are normal with trivial intersection, so they commute there. For a generator $d$ of $D$ and $k\in K$, the function $f(k)=[k,d]$ therefore takes values in the central subgroup $Z$ and is a homomorphism from $K$. Its values are killed by $m$ since $d^m=1$. The identity $sds^{-1}=d^\lambda$ gives, in additive notation, $f(sks^{-1})=\lambda^{-1}f(k)$. Thus $f([s,k])=(\lambda^{-1}-1)f(k)$. Iterating this identity $c$ times gives zero on the left because $K\subseteq Z_c(E)$. The coefficient $(\lambda^{-1}-1)^c$ on the right is invertible modulo $m$, so $f(k)=0$. Hence $K$ centralizes $D$. The groups $K$, $\langle s\rangle$ and $D$ generate $E$, proving that $D$ is normal.

Set $P=E/D$. The image of $K$ lies in $Z_c(P)$ and the quotient by that image is cyclic. Therefore $P/Z_c(P)$ is cyclic. For $c\ge1$, apply the elementary fact that a cyclic central quotient forces a group to be abelian to $P/Z_{c-1}(P)$. It follows that $P=Z_c(P)$. Since $K\cap D=1$, the homomorphism $E\longrightarrow H\times P$ given by the two quotient maps is injective.

## The ten-letter relation

Use lowercase letters for the indicated shifts and uppercase letters for their inverses. The cyclically reduced word
$$
 w=\mathtt{aaaBAbAbAB}
$$
returns to the identity in $H$. Its two exponent sums and signed area are zero. For an integer check, take the standard Heisenberg group with product
$$
 (i,j,t)(i',j',t')=(i+i',j+j',t+t'+ij').
$$
Substituting $(1,0,0)$ and $(0,1,0)$ for $a,b$ gives $(0,0,0)$. These coordinates suffice for all class-two groups because all commutators are central there, allowing one to collect any two-generator word into powers of $a$, $b$ and $[a,b]$. The first two coordinates record the abelianization and the third records the remaining central exponent for a balanced word. Accordingly $w$ is the identity on every pair in every group of class at most two.

Apply the embedding from the lemma with $c=2$. The projections of $w$ to $H$ and to $P$ are both trivial, so $w$ is a relation in $E$ for every lift of $(u,v)$. The ten successive base vertices before the final return have indices $0,11,22,33,16,5,29,18,35,24$, using $11e+r$ to index $(r,e)$. Its simplicity in $H$ implies simplicity in every lift.

## A separate logical certificate in each CSS sector

For group order $m$, row $X(j,g)$ contains $Q_{ij}(g),Q_{ij}(a_i g)$ for $i=0,1$, and $V(g),V(g b_j^{-1})$. Row $Z(i,g)$ contains $Q_{ij}(g),Q_{ij}(g b_j)$ for $j=0,1$, and $V(g),V(a_i^{-1}g)$. Each group label indexes four blocks $Q_{ij}(g)$ and one block $V(g)$. Use zero-based physical coordinates $(2i+j)\lvert H\rvert+11e+r$ and $4\lvert H\rvert+11e+r$. A fixed $X$ slice holds common $i$ and the two varying $j$ blocks. A fixed $Z$ slice holds common $j$ and the two varying $i$ blocks.

The $X(j,g)$ row includes $Q_{ij}(g),Q_{ij}(a_i g)$ for both $i$, together with $V(g),V(gb_j^{-1})$. The $Z(i,g)$ row includes $Q_{ij}(g),Q_{ij}(gb_j)$ for both $j$, together with $V(g),V(a_i^{-1}g)$. Thus a right-walk cycle gives zero $Z$ syndrome as an $X$ operator, and the inverse of its right-action walk gives the corresponding cycle in the left graph.

The following zero-based supports are in the order-55 base. Each listed dual has zero syndrome against the checks of the primal type. Each intersection has odd cardinality.

| Sector and slice | Support of the ten-cycle | Opposite-type dual support |
|---|---|---|
| $X,0$ | 11,16,22,29,33,35,79,84,88,90 | 11,189,220 |
| $X,1$ | 121,126,132,139,143,145,189,194,198,200 | 11,189,220 |
| $Z,0$ | 0,6,33,34,44,49,110,116,156,159 | 0,11,22,33,44 |
| $Z,1$ | 55,61,88,89,99,104,165,171,211,214 | 17,40,61,199,237 |

For each lifted check row, applying the group-algebra map induced by $\pi$ sends its support, with binary multiplicity, to its base check row. A lifted stabilizer therefore projects to a base stabilizer. Since the word closes in the lift, its single-slice edge support has zero syndrome. It projects to the corresponding support in the table, which is outside the base stabilizer space by the exhibited dual. Thus all four lifted placements are logical and have weight ten. No assertion about lifting the short base dual as an individual closed cycle is required.

The two-sector conclusion uses both projected pairs specified at the start. Knowing just one of the two projected pairs gives its ten-letter seed relation. The four base-dual certificates above use the specified opposite pair as well.


## A family attaining the ceiling

Take $E=H\times C_T$. The two coordinates in $C_T$ for the left shifts are $(-1,-1)$ and those for the right shifts are $(-5,-3)$. Number a qubit in a block by $T(11e+r)+t$, with $0\le t<T$. For every integer $T\ge34$ the resulting code has $[[275T,55T+4,10]]$, with both sector distances equal to ten. At $T=33$ the X sector contains a weight-nine logical. The exact finite onset concerns these four voltages. The upper bound in the preceding theorem permits arbitrary values and nonsplit extensions.

## Dimension of the attaining tower

Each lift pair at the stated signed voltages generates all of $H\times C_T$. The commutator $uvu^{-1}v^{-1}$ is a translation by 4 in $C_{11}$ and has zero central voltage after lifting. It generates the entire translation subgroup. In the quotient $C_5\times C_T$ each first lifted generator has first coordinate 1 and each second has first coordinate 2. After subtracting twice the first from the second, the $A$ pair yields a pure central 1. The $B$ pair yields a pure central 7, and five times its first generator gives a pure central $-25$. Since $\gcd(7,25)=1$, the $B$ pair also generates the full center and projects onto $C_5$.

A dependency of the $X(j,g)$ rows has one binary coefficient function $f_j(g)$ per $j$. Vanishing on $Q_{ij}$ requires invariance under left multiplication by $a_i$ for each $i$. Each $f_j$ is therefore constant. Both constants are unconstrained in the $V$ block, since each translate of a constant cancels its original. There are exactly two dependencies. Likewise right multiplication by the two $b_j$ gives exactly two $Z$ dependencies. Each check matrix has $110T$ rows of rank $110T-2$, giving $k=275T-2(110T-2)=55T+4$.

## Why examining one large period suffices

A minimum logical word has no proper nonempty zero-syndrome subset. If such a subset were logical, it would be a smaller one. If it were a stabilizer, removing it would give a smaller representative of the original logical. Consequently a minimum word is connected in the graph on qubits where sharing an opposite-type check gives adjacency. Otherwise every component would independently have zero syndrome.

In this tower, all six qubits in an $X$ row span at most six consecutive **steps** in the central integer coordinate, from $-1$ to $+5$ relative to the row layer. A $Z$ row similarly spans from $-5$ to $+1$. A connected support of at most nine qubits therefore lifts along a spanning tree to integer coordinates of total span at most $8\cdot6=48$. Every opposite-check center touched by the support lies in one interval of length at most $48+6=54$. Indeed for an $X$ support the incident $Z$-check offsets relative to its qubits lie between $-1$ and $+5$, and for a $Z$ support the corresponding offsets lie between $-5$ and $+1$.

For $T\ge55$, reduction modulo $T$ is injective on every interval of span at most 54. Thus the incidence pattern of the lifted support and of every one of its subsets is identical in the integer strip, the original period, and the reference period 55. A subset-minimal zero-syndrome support maps to a subset-minimal zero-syndrome support in the reference code. If that reference support is a single generator, anchor its row through any one matched qubit. The integer support and the six qubits of the anchored generator lie in an interval of span at most $48+6=54$, as they share a qubit. Equality of the reference supports gives equality as integer supports, and hence in the original period. A minimum logical of weight at most nine at any $T\ge55$ would therefore require a subset-minimal reference word other than a generator.

## Exhaustive finite checks and sharpness

The C++20 checker enumerates subset-minimal zero-syndrome supports through weight nine. Translating the central layer preserves both check sets. In each candidate choose a qubit whose pair (block, base-group element) is smallest and translate its layer to zero. That qubit is now the least physical index. This permits one root per block and base element, giving 275 roots per sector.

At a proper nonempty subset of the sought support, the syndrome is nonzero. Select an odd check and branch over its eligible qubits. Later siblings exclude the earlier candidates so the branch for the first available member of a true completion retains all its other members. Each added qubit can toggle at most four currently odd checks. Any set of odd checks with disjoint eligible qubits needs at least as many additions as checks. These two prunings retain a branch for every subset-minimal completion. At zero syndrome the checker compares the support directly against individual stabilizer rows.

The checker exhausts both sectors at every period from 34 through 55 inclusive. At each period, each sector has 110 normalized terminal supports, all single weight-six generators. The reference period 55 has 240,222 visited $X$ search nodes and 259,785 $Z$ nodes. Combined with the weight-ten upper witnesses, this proves both exact distances for all $T\ge34$. At $T=33$, the replay checks the $X$ support $\{0,1180,1202,1870,1892,2637,2659,2681,3272\}$. It has zero $Z$ syndrome and odd weight, whereas every $X$ stabilizer is a sum of even-weight rows.

The separate period-13 control is $[[3575,719,10]]$. The registered verifier accepts its native matrices with zero commutation violations, ranks 1,428, maximum generator weight six and maximum qubit degree four per sector. Its sampled distance upper bound is 12. The balanced witnesses and the independent weight-nine exhaustive check prove the value ten. The period-34 onset has 9,350 physical qubits, beyond the registered verifier's 4,096-qubit matrix cap.


## Reproduction

Run `python3 verify_hypercentral_tower.py` with Python 3.10+ and a C++20 compiler. The Python checks reconstruct both base check matrices, the four sector certificates, and every pair of lifts in the order-275 nonsplit example. They also check all 729 ordered auxiliary generator pairs of the class-two Heisenberg group over the field of three elements. The C++ search checks the period-13 control, period 33, and every period from 34 through 55. The finite-to-infinite argument is given above. With `--payload PATH`, the replay also writes the period-13 native matrices. The period-13 code fits the project's registered verifier. The period-34 code has 9,350 qubits and exceeds its 4,096-qubit limit.

References include the [finite period-ten code](https://github.com/Okidoki9903/unsolved-science/pull/3875), [a different tower with an integer-strip proof](https://github.com/Okidoki9903/unsolved-science/pull/3668), and [Kelley and Walker on voltage assignments in LDPC graphs](https://digitalcommons.unl.edu/mathfacpub/171/).

"""
from collections import deque
from itertools import product
import json

WORD = "aaaBAbAbAB"
LABELS = "abAB"
N = 55
MARKING = ((0, 1), (2, 2))
DUALS = {"X": ((11, 189, 220), (11, 189, 220)),
         "Z": ((0, 11, 22, 33, 44), (17, 40, 61, 199, 237))}


def need(test, message):
    if not test:
        raise ValueError(message)


def mul(u, v, period=5):
    return (u[0] + pow(3, u[1], 11)*v[0]) % 11, (u[1]+v[1]) % period


def inv(v, period=5):
    return (-pow(3, -v[1], 11)*v[0]) % 11, (-v[1]) % period


def number(x):
    return 11*x[1]+x[0]


def heisenberg_mul(u, v, modulus=None):
    z=(u[0]+v[0],u[1]+v[1],u[2]+v[2]+u[0]*v[1])
    return z if modulus is None else tuple(k % modulus for k in z)


def heisenberg_inv(u):
    return -u[0],-u[1],u[0]*u[1]-u[2]


def evaluate(word, start, shifts, operation):
    h=start
    for ch in word:
        h=operation(h, shifts[LABELS.index(ch)])
    return h


def parity_mask(coords):
    mask=0
    for q in coords:
        mask^=1<<q
    return mask


def commutes(mask, checks):
    return all((mask & row).bit_count() % 2 == 0 for row in checks)


def physical_base():
    a=MARKING
    gs=[(r,e) for e in range(5) for r in range(11)]
    hx=[]
    hz=[]
    for i in range(2):
        for g in gs:
            x=[4*N+number(g),4*N+number(mul(g,inv(a[i])))]
            z=[4*N+number(g),4*N+number(mul(inv(a[i]),g))]
            for j in range(2):
                x.extend(((2*j+i)*N+number(g),(2*j+i)*N+number(mul(a[j],g))))
                z.extend(((2*i+j)*N+number(g),(2*i+j)*N+number(mul(g,a[j]))))
            hx.append(parity_mask(x))
            hz.append(parity_mask(z))
    need(all(commutes(row,hz) for row in hx),"base commutation failure")
    shifts=a+tuple(map(inv,a))
    g=(0,0)
    walk=[]
    right=[]
    left=[]
    for char in WORD:
        j=LABELS.index(char)
        nxt=mul(g,shifts[j])
        walk.append(number(g))
        right.append((j%2,number(nxt if j<2 else g)))
        left.append((j%2,number(inv(g if j<2 else nxt))))
        g=nxt
    need(g==(0,0) and len(set(walk))==10,"base path is not a simple ten-cycle")
    need(len(set(right))==len(set(left))==10,"base edge repetition")
    rows={}
    for sector,edges,own,opposite in (("X",right,hx,hz),("Z",left,hz,hx)):
        controls=[]
        for i in range(2):
            support=sorted((2*i+j if sector=="X" else 2*j+i)*N+g for j,g in edges)
            witness=DUALS[sector][i]
            primal,dual=parity_mask(support),parity_mask(witness)
            need(commutes(primal,opposite) and commutes(dual,own),"nonzero base syndrome")
            intersection=sorted(set(support).intersection(witness))
            need(len(intersection) % 2 == 1,"base dual does not anticommute")
            controls.append(dict(slice=i,support=support,dual=list(witness),overlap=intersection))
        rows[sector]=controls
    return {"base_walk":walk,"sectors":rows}


def girth_control(voltage_a,voltage_b):
    """Compute exact seed girth by deleting each edge at the identity, then BFS."""
    base=MARKING
    elements=[(r,e,t) for e in range(5) for r in range(11) for t in range(10)]
    graph={v:[] for v in elements}
    for g in elements:
        for j,t in enumerate((voltage_a,voltage_b)):
            h=mul(g[:2],base[j])+((g[2]+t)%10,)
            # Retain each directed generator edge as a distinct undirected edge.
            e=(g,j)
            graph[g].append((h,e))
            graph[h].append((g,e))
    identity=(0,0,0)
    cycles=[]
    for neighbor,removed in graph[identity]:
        queue=deque([(identity,0)])
        seen={identity}
        while queue:
            vertex,dist=queue.popleft()
            if vertex==neighbor:
                cycles.append(1+dist)
                break
            for dest,e in graph[vertex]:
                if e!=removed and dest not in seen:
                    seen.add(dest)
                    queue.append((dest,dist+1))
    need(min(cycles)==10,"finite sharp seed missed")
    return min(cycles)


def nonsplit_and_noncentral():
    # C11 semidirect C25 maps onto C11 semidirect C5, with central kernel C5.
    for i,j in product(range(5),repeat=2):
        a,b=(0,1+5*i),(2,2+5*j)
        shifts=(a,b,inv(a,25),inv(b,25))
        need(evaluate(WORD,(0,0),shifts,lambda x,y:mul(x,y,25))==(0,0),
             "nonsplit central extension failed")
    # Add an arbitrary pair of voltages from the nonabelian class-two UT3(F3).
    aux=list(product(range(3),repeat=3))
    for a,b in product(aux,repeat=2):
        need(evaluate(WORD,(0,0,0),(a,b,heisenberg_inv(a),heisenberg_inv(b)),
                      lambda x,y:heisenberg_mul(x,y,3))==(0,0,0),"class-two auxiliary failed")
    return {"central_markings_checked":25,"nonabelian_auxiliary_markings_checked":729,
            "combined_nonsplit_two_hypercentral_markings":25*729}


def main():
    a,b=(1,0,0),(0,1,0)
    coords=evaluate(WORD,(0,0,0),(a,b,heisenberg_inv(a),heisenberg_inv(b)),heisenberg_mul)
    need(coords==(0,0,0),"word has a nonzero exponent sum or signed area")
    results={"word":WORD,"integral_free_class_two_coordinates":coords,
             "base":physical_base(),"H_times_C10_seed_girth":
             {"A_shifts_9_9":girth_control(9,9),"B_shifts_5_7":girth_control(5,7)},
             "extension_controls":nonsplit_and_noncentral()}
    print(json.dumps(results,indent=2))


def check_extension():
    main()


TOWER_SOURCE = r"""
// Exhaustive low-weight search for one central period. Requires C++20.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Row = std::array<int, 6>;
using Sparse = std::vector<int>;
constexpr int h = 55;
constexpr int max_weight = 9;
constexpr int labels[] = {11, 24};
constexpr int a_shift[] = {-1, -1};
constexpr int b_shift[] = {-5, -3};

int mod(int a, int m) { return (a % m + m) % m; }
int product(int g, int w) {
    constexpr int powers[] = {1, 3, 9, 5, 4};
    return 11 * ((g / 11 + w / 11) % 5) + (g % 11 + powers[g / 11] * (w % 11)) % 11;
}
int inverse(int a) {
    for (int x = 0; x < h; ++x) if (product(a,x) == 0) return x;
    throw std::runtime_error("inverse missing");
}

struct Matrices {
    int period;
    std::vector<Row> x, z;
    int index(int block, int g, int s) const {
        return (block*h + g)*period + mod(s,period);
    }
    explicit Matrices(int t) : period(t) {
        for (int i = 0; i < 2; ++i) for (int g = 0; g < h; ++g) for (int s=0;s<t;++s) {
            Row u{}, v{};
            for(int j=0; j<2; ++j) {
                u[2*j] = index(2*j+i,g,s);
                u[2*j+1] = index(2*j+i,product(labels[j],g),s+a_shift[j]);
                v[2*j] = index(2*i+j,g,s);
                v[2*j+1] = index(2*i+j,product(g,labels[j]),s+b_shift[j]);
            }
            u[4] = v[4] = index(4,g,s);
            u[5] = index(4,product(g,inverse(labels[i])),s-b_shift[i]);
            v[5] = index(4,product(inverse(labels[i]),g),s-a_shift[i]);
            std::sort(u.begin(),u.end()); std::sort(v.begin(),v.end());
            if (std::adjacent_find(u.begin(),u.end()) != u.end() ||
                std::adjacent_find(v.begin(),v.end()) != v.end())
                throw std::runtime_error("generator does not have six distinct qubits");
            x.push_back(u); z.push_back(v);
        }
    }
};

struct Search {
    int period, width;
    const std::vector<Row>& checks;
    std::set<Row> generators;
    std::vector<Sparse> incidences;
    Sparse odd, pos, support, tags;
    std::vector<bool> excluded;
    int stamp=0, degree=0;
    uint64_t nodes=0, checked_generators=0;
    Sparse unclassified;

    Search(int t, const std::vector<Row>& opposite, const std::vector<Row>& own)
        : period(t), width(5*h*t), checks(opposite), generators(own.begin(), own.end()),
          incidences(width), pos(checks.size(),-1), tags(width), excluded(width,false) {
        for (int r=0;r<(int)checks.size();++r) for (int q:checks[r]) incidences[q].push_back(r);
        for(const auto& col:incidences) degree=std::max(degree,(int)col.size());
    }

    void toggle(int q) {
        for(int r:incidences[q]) {
            if (pos[r] < 0) { pos[r]=odd.size(); odd.push_back(r); }
            else {
                int last=odd.back(); odd[pos[r]]=last; pos[last]=pos[r];
                odd.pop_back(); pos[r]=-1;
            }
        }
    }
    bool found_unknown() {
        if(support.size()==6) {
            Row u{};
            std::copy(support.begin(),support.end(),u.begin());
            std::sort(u.begin(),u.end());
            if(generators.count(u)) { ++checked_generators; return false; }
        }
        unclassified=support;
        return true;
    }
    bool visit(int remaining) {
        ++nodes;
        if(odd.empty()) return found_unknown();
        if((int)odd.size() > remaining*degree) return false;
        ++stamp; int pack=0, best=-1, smallest=7;
        for (int r:odd) {
            bool disjoint=true; int count=0;
            for (int q:checks[r]) if (!excluded[q]) {
                ++count;
                if(tags[q]==stamp) disjoint=false;
            }
            if(!count) return false;
            if(disjoint) {
                if(++pack>remaining) return false;
                for(int q:checks[r]) if(!excluded[q]) tags[q]=stamp;
            }
            if(count<smallest) {smallest=count;best=r;}
        }
        Row siblings{}; int ns=0;
        for (int q:checks[best]) if(!excluded[q]) {
            excluded[q]=true; siblings[ns++]=q; support.push_back(q); toggle(q);
            bool stop=visit(remaining-1);
            toggle(q); support.pop_back();
            if(stop) return true;
        }
        for(int i=0;i<ns;++i) excluded[siblings[i]]=false;
        return false;
    }
    void run() {
        for(int root=0;root<width;++root) {
            excluded[root]=true;
            if(root%period) continue;
            support.push_back(root); toggle(root);
            bool stop=visit(max_weight-1);
            toggle(root); support.pop_back();
            if(stop) return;
        }
    }
};


void require(bool p, const std::string& message) {
    if (!p) throw std::runtime_error(message);
}
void verify_base_words() {
    const std::string relator="aabbaBAAAB";
    Matrices base(1);
    std::array<std::set<int>,2> words;
    for (bool is_x:{true,false}) {
        int g=0, ea=0, eb=0;
        auto& support=words[is_x?0:1];
        for(char c:relator) {
            bool positive=c=='a' || c=='b';
            int j=c=='a' || c=='A'?0:1, u=labels[j];
            (j==0?ea:eb)+=positive?1:-1;
            int next, qubit;
            if(is_x) {
                next=product(g,positive?u:inverse(u));
                qubit=base.index(j,positive?next:g,0);
            } else {
                next=product(positive?inverse(u):u,g);
                qubit=base.index(2*j,positive?g:next,0);
            }
            require(support.insert(qubit).second,"physical edge repeated in a base word");
            g=next;
        }
        require(g==0 && ea==0 && eb==0 && support.size()==10,"balanced word did not close with weight ten");
        const auto& checks=is_x?base.z:base.x;
        for(const Row& row:checks) {
            unsigned parity=0;
            for(int q:row) parity^=support.count(q);
            require(!parity,"base word has nonzero opposite syndrome");
        }
    }
    std::set<int> common;
    for(int q:words[0]) if(words[1].count(q)) common.insert(q);
    require(common==std::set<int>{26},"base words do not form the stated anticommuting pair");
}
void verify_transition() {
    Matrices m(33);
    std::set<int> support={0,2637,3272,1180,2681,1892,1870,2659,1202};
    for(const Row& row:m.z) {
        unsigned parity=0;
        for(int q:row) parity ^= support.count(q);
        require(!parity,"period-33 weight-nine witness has nonzero syndrome");
    }
    require(support.size()==9,"period-33 witness must have odd weight");
}
void emit_payload(int t,const char* path) {
    Matrices m(t);
    std::ofstream out(path);
    require(bool(out),"cannot open output file");
    out<<"{\"name\":\"Five-block cyclic cover at period "<<t<<"\",\"max_weight_limit\":6,\"claimed_distance\":10";
    for(bool x:{true,false}) {
        const auto & rows=x?m.x:m.z;
        out<<",\""<<(x?"H_X":"H_Z")<<"\":[";
        for(size_t r=0;r<rows.size();++r) {
            if (r) out<<',';
            out<<'[';
            unsigned p=0;
            for(int q=0;q<5*h*t;++q) {
                if(q) out<<',';
                bool one=p<6 && rows[r][p]==q;
                out<<int(one);
                if(one) ++p;
            }
            out<<']';
        }
        out<<']';
    }
    out<<"}\n";
    require(bool(out),"native matrix write failed");
}
void run_period(int period,bool certify,bool quiet=false) {
    Matrices m(period);
    if(!quiet) std::cout<<"period "<<period;
    for (bool is_x:{true,false}) {
        Search s(period,is_x?m.z:m.x,is_x?m.x:m.z);
        s.run();
        if(!quiet) {
            std::cout<<(is_x?" X":" Z")<<"(nodes="<<s.nodes<<",generators="<<s.checked_generators
                     <<",unclassified="<<s.unclassified.size()<<")";
        }
        if(certify)
            require(s.unclassified.empty() && s.checked_generators==110,"short support was not a listed stabilizer generator");
    }
    if(!quiet) std::cout<<std::endl;
}
int main(int argc,char**argv) {
    try {
        verify_base_words();
        verify_transition();
        if(argc==4 && std::string(argv[1])=="--scan") {
            int low=std::stoi(argv[2]), high=std::stoi(argv[3]);
            require(low>=1 && high>=low,"invalid period interval");
            for(int t=low;t<=high;++t) run_period(t,false);
            return 0;
        }
        if(argc==4 && std::string(argv[1])=="--payload") {
            // Period 13 fits the native verifier and has its own exact distance certificate.
            int t=std::stoi(argv[2]);
            require(t==10 || t==12 || t==13,"supported small controls are 10, 12 and 13");
            run_period(t,true);
            emit_payload(t,argv[3]);
            return 0;
        }
        require(argc==1,"usage: verify_tower [--scan LOW HIGH | --payload PERIOD FILE]");
        run_period(13,true);
        for(int t=34;t<=55;++t) run_period(t,true,t!=34 && t!=55);
        std::cout<<"PASS: both balanced base words have weight 10, zero syndrome and intersection {26}.\n"
                 <<"PASS: period 33 has an odd-weight X operator of weight 9 with zero Z syndrome.\n"
                 <<"PASS: periods 34 through 55 and the period-13 control have only listed generators as short terminals.\n";
    } catch(const std::exception& error) {
        std::cerr<<"FAIL: "<<error.what()<<"\n";
        return 1;
    }
}
"""

if __name__ == "__main__":
    import argparse
    from pathlib import Path
    import subprocess
    import tempfile
    parser = argparse.ArgumentParser(description="Check the group extension theorem and the exact cyclic plateau.")
    parser.add_argument("--payload",type=Path,help="also emit the period-13 matrices to the given file")
    options = parser.parse_args()
    check_extension()
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp)/"verify_tower.cpp"
        binary = Path(tmp)/"verify_tower"
        source.write_text(TOWER_SOURCE)
        subprocess.run(["c++","-std=c++20","-O3",str(source),"-o",str(binary)],check=True)
        subprocess.run([str(binary)],check=True)
        if options.payload:
            if options.payload.exists(): raise FileExistsError(options.payload)
            subprocess.run([str(binary),"--payload","13",str(options.payload)],check=True)
