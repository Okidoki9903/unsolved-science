"""# The exact rate at distance seven for abelian binomial bicycle codes

For regular binary two-block group-algebra CSS codes over any finite abelian group, with one binomial block and at most four terms in the other block, the largest encoding rate at distance at least seven is **1/9**. At equality, the smallest connected code is a 54-qubit example encoding six logical qubits at distance seven. The standard two-block construction allows the mixed monomial in this realization on the rectangular torus C₉×C₃.

More generally, an infinite connected family attains the same rate and distance. It contains one code with parameters [[18s, 2s, 7]] for every integer s≥3, and all twists attain these parameters for s≥4. The finite parameter set [[54,6,7]] was previously listed by the QEC Challenge. We establish the sharp class-wide rate bound and provide exact certificates for the displayed matrices. This family has rate 11.11% and fixed minimum distance.

[Previously listed 54-qubit parameter set](https://qecchallenge.com/codes/54-6-7.html)

## The quotient dimension and the distance ceiling from one cycle

Let R be the binary group algebra of a finite abelian group. The two check matrices are H_X = [A | B] and H_Z = [Bᵀ | Aᵀ] with the regular translation matrix of each algebra element. Translating either support preserves physical parameters by coordinate and check permutations. Normalize A=1+x, let t be the order of x, let Q=G/⟨x⟩ have size s, and write B̄ for the image of B in the group algebra of Q. The quotient R/(A) is the group algebra of Q. Both ranks of the CSS checks equal the dimension of the ideal (A,B), since inversion and exchange of the two blocks relate the two matrices. With h=nullity of multiplication by B̄, the parameters therefore satisfy

    n=2ts,   k=2h,   R_code = h/(ts) ≤ 1/t.

If k>0, the distance is at most t. Indeed, the kernel K of 1+x is spanned by the length-t cycle sum E=1+x+…+xᵗ⁻¹ on each coset. Multiplication by B on these s basis vectors is multiplication by B̄ on Q. Thus K/BK has dimension h>0 and contains the nonzero image of at least one cycle sum. A word (u,0) with u in K is a Z stabilizer exactly when (u,0)=(Bw,Aw), or u belongs to BK. This yields a logical of weight t. Interchanging the sectors gives the same bound.

If B̄ is nonzero, each row of its regular translation matrix is nonzero and each column has at most four ones. A column basis must cover all s rows, so its rank is at least s/4. In particular R_code≤3/(4t). At distance ≥7 this is at most 3/28, strictly below 1/9.

## The two-fiber calculation

For a possible code with rate at least 1/9 and distance at least seven, the previous bounds force 7≤t≤9 and B̄=0. Each coset contains an even number of B terms. If all terms are in one coset, translate them to ⟨x⟩. We can solve B=(1+x)C there because B has even parity. Complementing C with E if necessary gives weight at most floor(t/2). The word (C,1) is syndrome-free and logical because its second component has odd coset parity. Its total weight is at most five. A vanishing B also gives a weight-one logical.

The sole remaining shape has two terms on each of two distinct cosets. Translate one pair to start at 1. Reverse each pair if necessary and choose its starting element to normalize its short arc length. Then

    B = (1+xᵃ) + y(1+xᵇ) = (1+x)C,
    C = Cₐ + y Cᵦ,    Cₗ = 1+x+…+xˡ⁻¹,
    1≤a,b≤floor(t/2),    y outside ⟨x⟩.

For any word (u,v), the syndrome is zero exactly when h₀=u+Cv belongs to ker(1+x). Once the syndrome vanishes, the word is a stabilizer exactly when h₀=0 and v lies in the image of 1+x. The image consists of the words with even parity on every x-coset. These statements follow directly from the boundary (Bw,Aw)=(CAw,Aw).

Take any subset T of one x-cycle as v. Choose the upper sites CₐT+eE on its coset and CᵦT+fE on the y-coset, with e,f each zero or one. These form a logical whenever T has odd size or at least one of e,f equals one. No assumption on the order of y or its twist enters, since the two cosets are distinct. Minimizing the sum of the three binary weights over the at most 2ᵗ⁺² assignments gives the following upper bounds. Rows index a and columns index b. The verifier records the actual support of each displayed bound and directly checks its syndrome and logical test.

| t | One-fiber upper bounds, separate rows delimited by / |
|---|---|
| 7 | 3 4 5 / 4 5 6 / 5 6 4 |
| 8 | 3 4 5 4 / 4 4 6 4 / 5 6 5 4 / 4 4 4 2 |
| 9 | 3 4 5 5 / 4 5 6 7 / 5 6 3 6 / 5 7 6 4 |

Every entry for t=7,8 is at most six. At t=9 the only candidates with distance at least seven have arc lengths {2,4}, and 1/t=1/9. This proves the upper bound without a size limit on the ambient group. When a translation presentation has disconnected components, its components are identical after normalization by their difference subgroup. For direct sums with different parameters, a positive-rate sum has a positive-dimension component at least as efficient as the sum, and a logical of that component embeds in the total code.

## Equality, smallest length and arbitrarily many quotient layers

At equality the connected group is generated by x and y, with x⁹=1 and yˢ=xᶜ, 0≤c<9. Interchanging the two B cosets exchanges their arc lengths and replaces y with another generator of Q. Thus we may take a=2, b=4. Distinct values of c need not represent inequivalent codes under every coordinate permutation.

For s=2 through 6 the verifier builds every one of the nine twists and uses an exact physical cutoff in both sectors. It chooses one anchor in each block, which covers every minimum support by translation. An independent all-physical-anchor run checks the displayed 54-qubit example and the eight-layer reference. The 54-qubit minimum also passes an unrelated meet-in-the-middle exclusion through weight six by joining equal-syndrome support halves of size at most three.

| s | Length | Twists giving distance 7 |
|---|---:|---|
| 2 | 36 | None. Six has six twists and five has three twists. |
| 3 | 54 | 0,3,4,5,6,7,8 |
| 4,5,6 | 72,90,108 | All nine |
| At least 7 | 18s | All nine, by the localization proof below |

At s=3,c=0, ranks are 24 in both sectors. The complete matrices have maximum check weight six. With the published zero-based labeling, the X word occupies 0,2,4,6,34,50,52, and the Z word occupies 0,1,2,8,18,26,53. The verifier checks physical syndromes and non-membership in the corresponding stabilizer row spans.

To extend the lower bound to arbitrary s≥7, suppose a logical (u,v) of weight at most six exists. Its v component is nonzero, since v=0 would require at least nine sites for nonzero u in ker(1+x). At most six quotient layers have nonzero v, so some layer has v=0. Split the occupied v-layers into runs between zeros. On each layer i,

    uᵢ = C₂vᵢ + C₄vᵢ₋₁ + eᵢE

with the appropriate rotation at the twist. A nonzero eᵢ away from the occupied runs and their immediate following layers would produce nine sites by itself. The supports therefore split into disjoint runs, each together with its one following layer. At least one run is logical, since otherwise their sum would be a stabilizer. Equivalently, that run has some odd vᵢ or nonzero eᵢ. It contains at most six occupied layers plus one following zero. Open the cycle at a zero and choose x-origins consecutively along this run, which absorbs any y-boundary twist. Embed the run and its following zero into the untwisted eight-layer code and fill its remaining layers with zeros. This yields a logical of the same weight and contradicts that finite code's verified absence of logicals through six. The one-fiber upper witness at t=9 gives seven at all sizes. Group inversion and block exchange identify the X and Z sectors.

## Relation to the other weight splits

For a connected three-plus-three presentation normalize the blocks to A=1+X+Y and B=1+U+V. A length bound from the earlier abelian study is reproduced here with a new independent census.

Let two commuting monomial maps X,Y act transitively and regularly on ℓ coordinate lines, with each translation relation acting by one nonzero scalar on the whole space. Work over an algebraically closed binary field. The orbit of one coordinate spans the module. In the quotient by 1+X+Y, we may set y=1+x. The zero-translation subgroup of exponent pairs is a lattice of index ℓ. Every nonzero lattice relation (i,j) then gives xⁱ(1+x)ʲ=λ, where λ is nonzero. Clearing denominators gives a nonzero polynomial, since rational powers of x and 1+x have independent valuations at 0 and 1. Its degree is at most L(i,j)=max(|i|,|j|,|i+j|). The cyclic quotient, even after inverting x and 1+x, has dimension at most that degree. Thus the nullity of 1+X+Y is at most the shortest nonzero lattice L-length. The L-unit hexagon has area three. If the shortest length is r, the interiors of the lattice translates of its radius-r/2 hexagon are disjoint, giving 3r²/4≤ℓ. This proves nullity at most 2√(ℓ/3).

Write H=⟨X,Y⟩, h=|H|, s=[G:H]. The ordinary regular action gives dimension at most 2√(h/3) for S=K[H]/(A), with K the algebraically closed binary field. The module K[G]/(A) consists of s copies of S. The commuting, invertible H-translations on S admit a common invariant flag with one-dimensional factors by common eigenvectors and induction on dimension. Taking s copies of each flag term gives a flag stable under U and V. On each graded factor those translations act on the s cosets transitively and regularly as permutations of coordinate lines, since H, U and V generate G. A translation relation in the coset action lies in H and hence acts by the same nonzero scalar on every coordinate of the factor. The bound just proved therefore gives nullity of B at most 2√(s/3) on each factor. Nullity on the full filtered space is at most the sum of those nullities. Its cokernel is K[G]/(A,B), whose dimension equals k/2. Scalar extension preserves the binary ranks. It follows that k/n≤4/(3√|G|). At rate at least 1/8 this forces |G|≤113.

The independent C++ verifier enumerates all finite abelian invariant-factor groups through order 113. On each group it lists every distinct three-site support up to translation by putting each of its three sites at zero and keeping the lexicographically least normalized support. It retains pairs up to block exchange; such an exchange preserves distance. It requires connectedness by checking |H_A|·|H_B|=|G|·|H_A∩H_B| for the two difference subgroups. Binary elimination first tests the ranks of the individual blocks, then the joint rank for every eligible pair. For a rate-qualified case it builds the physical checks and seeks an explicit zero-syndrome word through weight six outside the own-sector stabilizer row span. Translation permits two anchors. Branching at an unsatisfied check is complete for a minimum logical support, because any completion contains another site of that check and a minimum logical contains no proper nonempty syndrome-free subword. The code exits with an error on any unresolved input. The run includes 209 invariant-factor groups, 153,302 individually normalized triples, 494,720 connected rank-tested pairs, and 4,091 qualifying pairs. All 4,091 gave a weight-six-or-lighter physical logical. These independent counts reproduce the earlier census. The earlier distance-by-distance counts are 1,719 at two, 686 at four, and 1,686 at six.

A monomial block is invertible and has k=0. If a block vanishes and k>0, a unit vector outside the other block's image gives a logical of weight one. Up to exchanging the blocks, combined weight at most six leaves precisely the already treated binomial and three-plus-three cases. Consequently every positive-rate regular abelian two-block code of combined check weight at most six at R≥1/8 has **d≤6**. The known [[62,10,6]] and [[72,12,6]] attain six in this range. We claim the sharper rate 1/9 at distance ≥7 only for the binomial class. The new family falls below the PHYS-0001 target rate and does not supply a circuit threshold.


## Reproduce

The standalone command checks the full finite evidence, including the independent three-plus-three census. It requires Python 3.8 or later and a C++17 compiler. The individual sources are also supplied for inspection.

```sh
python3 verify_weight_six_frontier.py --output certificates.json --dense-54 PHYS_0001_54_6_7.json
```

The pinned catalogue adapter independently gives exact overall distance 7 by meet-in-the-middle, both sector fields equal to seven, and both ranks equal to 24. Its finite target flag is false at rate 1/9. The full adapter output is in `official_54.json`.
"""

import argparse
import json
from itertools import combinations
from pathlib import Path

def weight(word):
    return bin(word).count("1")

def bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit

def rotate(word, offset, period):
    offset %= period
    return ((word << offset) | (word >> (period - offset))) & ((1 << period) - 1)

def arc_product(word, length, period):
    result = 0
    for offset in range(length):
        result ^= rotate(word, offset, period)
    return result

def local_table(period):
    """A word has lower sites T, upper sites C_a T + eE and C_b T + fE."""
    full = (1 << period) - 1
    tables = []
    certificates = []
    for a in range(1, period // 2 + 1):
        line, witnesses = [], []
        for b in range(1, period // 2 + 1):
            candidates = []
            for v in range(1 << period):
                ca, cb = arc_product(v, a, period), arc_product(v, b, period)
                for e in (0, full):
                    for f in (0, full):
                        if not (weight(v) % 2 or e or f):
                            continue
                        u0, u1 = ca ^ e, cb ^ f
                        candidates.append((weight(v) + weight(u0) + weight(u1), v, u0, u1))
            best, v, u0, u1 = min(candidates)
            # Independent two-coset syndrome check with (1+x) acting by rotations.
            assert u0 ^ rotate(u0, 1, period) == v ^ rotate(v, a, period)
            assert u1 ^ rotate(u1, 1, period) == v ^ rotate(v, b, period)
            h0, h1 = u0 ^ arc_product(v, a, period), u1 ^ arc_product(v, b, period)
            assert h0 in (0, full) and h1 in (0, full)
            assert h0 or h1 or weight(v) % 2
            line.append(best)
            witnesses.append(dict(v=list(bits(v)), u0=list(bits(u0)), u1=list(bits(u1))))
        tables.append(line)
        certificates.append(witnesses)
    return dict(table=tables, certificates=certificates)

def row_basis(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length()-1
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return pivots

def is_logical(word, pivots):
    while word:
        p = word.bit_length()-1
        if p not in pivots:
            return True
        word ^= pivots[p]
    return False

def matrices(layers, twist):
    """Rows of the direct regular action with x^9=1, y^layers=x^twist."""
    period = 9
    size = period*layers
    def shift(r, dx, dy):
        y, x = divmod(r, period)
        carry, y = divmod(y+dy, layers)
        return period*y + (x+dx+twist*carry)%period
    a = ((0,0),(1,0))
    b = ((0,0),(2,0),(0,1),(4,1))
    def records(left, right, sign):
        rows=[]
        for r in range(size):
            support = [shift(r, sign*dx, sign*dy) for dx,dy in left]
            support += [size+shift(r, sign*dx, sign*dy) for dx,dy in right]
            assert len(set(support))==6
            rows.append(sum(1 << q for q in support))
        return rows
    return records(a,b,-1), records(b,a,1)

def find_word(opposite, same, cap, all_anchors=False):
    """Cover every possible minimum logical with weight at most cap."""
    n = 2 * len(opposite)
    stabilizers = row_basis(same)
    columns = [sum(1 << i for i,row in enumerate(opposite) if row >> q & 1) for q in range(n)]
    max_degree=max(map(weight,columns))
    roots = range(n) if all_anchors else (0, n//2)
    for root in roots:
        # A regular translation moves any chosen site to the origin of its block.
        # In all-anchor mode take the least occupied site as root.
        future = ((1 << n)-1) ^ ((1 << (root+1))-1)
        def search(word, syndrome, available, remaining):
            if not syndrome:
                return word if is_logical(word, stabilizers) else 0
            if not remaining or weight(syndrome)>max_degree*remaining:
                return 0
            choices = min((opposite[j]&available for j in bits(syndrome)),key=weight)
            for q in bits(choices):
                available ^= 1 << q
                answer=search(word | (1 << q),syndrome ^ columns[q],available,remaining-1)
                if answer:
                    return answer
            return 0
        found=search(1 << root, columns[root], future, cap-1)
        if found:
            assert all(weight(row & found)%2==0 for row in opposite) and is_logical(found,stabilizers)
            return sorted(bits(found))
    return None

def certify(layers, twist, all_anchors=False):
    x,z = matrices(layers,twist)
    size=9*layers
    assert len(row_basis(x))==len(row_basis(z))==8*layers
    assert all(weight(a&b)%2==0 for a in x for b in z)
    local=[]
    for name,opp,own in (("X",z,x),("Z",x,z)):
        for cutoff in range(2,8):
            w = find_word(opp,own,cutoff,all_anchors)
            if w is not None:
                assert len(w)==cutoff
                local.append((len(w),w))
                break
    assert len(local)==2 and local[0][0]==local[1][0]
    return dict(n=2*size,k=2*layers,d_X=local[0][0],d_Z=local[1][0],X=local[0][1],Z=local[1][1])

def join_check(opposite,same,n):
    """Independent meet-in-the-middle exclusion through six, without symmetry."""
    synd=[sum(1<<i for i,r in enumerate(opposite) if r>>q&1) for q in range(n)]
    basis=row_basis(same)
    buckets={}
    for t in range(4):
        for sites in combinations(range(n),t):
            word=0
            signal=0
            for site in sites:
                word|=1<<site
                signal^=synd[site]
            matching=buckets.setdefault(signal,[])
            for other in matching:
                assert not is_logical(word^other,basis)
            matching.append(word)

def verify_known_attainer():
    size=31
    a=(0,1,12)
    b=(0,3,8)
    def rows(left,right,sgn):
        return [sum(1<<((r+sgn*i)%size) for i in left)
                +sum(1<<(size+(r+sgn*i)%size) for i in right) for r in range(size)]
    x,z=rows(a,b,-1),rows(b,a,1)
    assert 2*size-len(row_basis(x))-len(row_basis(z))==10
    assert all(weight(i&j)%2==0 for i in x for j in z)
    for opposite,same in [(x,z),(z,x)]:
        assert find_word(opposite,same,5,True) is None
        assert len(find_word(opposite,same,6,True))==6
    print('Known cyclic 62-site control attains distance six at rate 10/62.')

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--output',help='Write the local words and physical small-quotient reports as JSON.')
    p.add_argument('--dense-54',help='Export the [[54,6,7]] dense physical matrix as JSON.')
    opts=p.parse_args()
    verify_known_attainer()
    results={str(t):local_table(t) for t in (7,8,9)}
    assert results['7']['table']==[[3,4,5],[4,5,6],[5,6,4]]
    assert results['8']['table']==[[3,4,5,4],[4,4,6,4],[5,6,5,4],[4,4,4,2]]
    assert [(i+1,j+1) for i,r in enumerate(results['9']['table']) for j,v in enumerate(r) if v>=7]==[(2,4),(4,2)]
    cases={}
    for layers in range(2,7):
        for twist in range(9):
            cases[f'{layers},{twist}']=certify(layers,twist)
    cases['8,0']=certify(8,0,all_anchors=True)
    example=certify(3,0,all_anchors=True)
    x,z=matrices(3,0)
    for opposite,same in ((x,z),(z,x)):
        join_check(opposite,same,54)
    for layers in range(2,7):
        ds=[cases[f'{layers},{c}']['d_X'] for c in range(9)]
        print(f'{layers} quotient layers, distances indexed by twist: {ds}')
    assert cases['3,0']['d_X']==cases['8,0']['d_X']==7
    assert all(cases[f'{s},{c}']['d_X']==7 for s in (4,5,6) for c in range(9))
    assert max(cases[f'2,{c}']['d_X'] for c in range(9))<7
    print('Attaining rectangular code:',json.dumps(example,sort_keys=True))
    if opts.output:
        Path(opts.output).write_text(json.dumps(dict(local=results,physical=cases,example=example),indent=2)+'\n')
    if opts.dense_54:
        dense=dict(name='Binomial four-term bicycle on C9 x C3',max_weight_limit=6,claimed_distance=7)
        for key,rows in [('H_X',x),('H_Z',z)]:
            dense[key]=[[row>>q&1 for q in range(54)] for row in rows]
        Path(opts.dense_54).write_text(json.dumps(dense,separators=(',',':'))+'\n')

CPP_SOURCE = r'''// Independent census for the older three-plus-three lemma at rate at least 1/8.
// C++17, GCC or Clang. Uses at most 113 syndrome bits and 226 physical bits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using Mask=unsigned __int128;
using Physical=array<uint64_t,4>;
using Triple=array<int,3>;
Mask bit(int k){return Mask(1)<<k;}
int degree(Mask a){return __builtin_popcountll((uint64_t)a)+__builtin_popcountll((uint64_t)(a>>64));}
int top(Mask a){
    uint64_t h=a>>64;return h?127-__builtin_clzll(h):63-__builtin_clzll((uint64_t)a);
}
int low(Mask a){
    uint64_t l=a;return l?__builtin_ctzll(l):64+__builtin_ctzll((uint64_t)(a>>64));
}
bool insert(vector<Mask>& basis,Mask v){
    while(v){int i=top(v);if(!basis[i]){basis[i]=v;return true;}v^=basis[i];}
    return false;
}
void toggle(Physical& a,int q){a[q/64]^=uint64_t(1)<<(q%64);}
int top(const Physical& a){
    for(int i=3;i>=0;i--)if(a[i])return i*64+63-__builtin_clzll(a[i]);
    return -1;
}
bool reduce(const vector<Physical>& basis,Physical& v){
    while(true){
        int i=top(v);if(i<0)return false;if(!basis[i][i/64])return true;
        for(int j=0;j<4;j++)v[j]^=basis[i][j];
    }
}
struct Group{
    int m;
    vector<vector<int>> add;
    vector<int> neg;
    Group(const vector<int>& factors):m(1){
        for(int f:factors)m*=f;
        add.assign(m,vector<int>(m));neg.resize(m);
        for(int u=0;u<m;u++)for(int v=0;v<m;v++){
            int a=u,b=v,w=0,scale=1;
            for(int f:factors){
                w+=scale*((a%f+b%f)%f);a/=f;b/=f;scale*=f;
            }
            add[u][v]=w;if(w==0)neg[u]=v;
        }
    }
    Mask subgroup(int a,int b)const{
        vector<int> todo={0};Mask seen=1;
        for(size_t i=0;i<todo.size();i++)for(int step:{a,b}){
            int j=add[todo[i]][step];if(!(seen&bit(j))){seen|=bit(j);todo.push_back(j);}
        }
        return seen;
    }
};
struct Piece{Triple support;Mask subgroup;vector<Mask> piv;int rank;};
struct Stats{long long groups=0,supports=0,screened=0,qualified=0,witnessed=0;};
class PhysicalTest{
    int m;
    vector<Mask> col;
    vector<array<int,6>> opp;
    vector<Physical> piv;
    vector<int> selected;
    vector<bool> held;
    int root=0;
    bool search(Mask syndrome,int depth){
        if(!syndrome){
            Physical w={};for(int q:selected)toggle(w,q);
            if(!reduce(piv,w))return false;
            Mask direct=0;for(int q:selected)direct^=col[q];
            assert(!direct && selected.size()<=6);return true;
        }
        if(!depth || degree(syndrome)>3*depth)return false;
        int chosen=-1,score=7;
        for(Mask active=syndrome;active;active-=active&-active){
            int check=low(active),ways=0;
            for(int q:opp[check])if(q>root&&!held[q])ways++;
            if(!ways)return false;if(ways<score){score=ways;chosen=check;}
        }
        for(int q:opp[chosen])if(q>root&&!held[q]){
            held[q]=true;selected.push_back(q);
            if(search(syndrome^col[q],depth-1))return true;
            selected.pop_back();held[q]=false;
        }
        return false;
    }
public:
    PhysicalTest(const Group& g,const Triple& a,const Triple& b):m(g.m),col(2*m),opp(m),piv(2*m),held(2*m,false){
        vector<Physical> own(m);
        for(int r=0;r<m;r++)for(int j=0;j<3;j++){
            int l=g.add[r][a[j]],t=m+g.add[r][b[j]];
            opp[r][j]=l;opp[r][3+j]=t;col[l]|=bit(r);col[t]|=bit(r);
            toggle(own[r],g.add[r][g.neg[b[j]]]);toggle(own[r],m+g.add[r][g.neg[a[j]]]);
        }
        for(auto w:own){
            if(reduce(piv,w))piv[top(w)]=w;
        }
    }
    bool witness(){
        for(int r: {0,m}){
            root=r;held[r]=true;selected={r};
            if(search(col[r],5))return true;
            held[r]=false;
        }
        return false;
    }
};
void inspect(const vector<int>& factors,Stats& counts){
    Group g(factors);int m=g.m,maxRank=m-(m+7)/8;
    counts.groups++;vector<Piece> pieces;
    for(int a=1;a<m;a++)for(int b=a+1;b<m;b++){
        Triple support={0,a,b};bool canonical=true;
        for(int source:{a,b}){
            Triple moved;for(int j=0;j<3;j++)moved[j]=g.add[support[j]][g.neg[source]];
            sort(moved.begin(),moved.end());if(moved<support)canonical=false;
        }
        if(!canonical)continue;counts.supports++;
        vector<Mask> piv(m);int rank=0;
        for(int t=0;t<m;t++){
            if(insert(piv,bit(t)|bit(g.add[t][a])|bit(g.add[t][b])))rank++;
            if(rank>maxRank)break;
        }
        if(rank<=maxRank)pieces.push_back({support,g.subgroup(a,b),std::move(piv),rank});
    }
    for(size_t i=0;i<pieces.size();i++)for(size_t j=i;j<pieces.size();j++){
        auto& a=pieces[i];auto& b=pieces[j];
        if(degree(a.subgroup)*degree(b.subgroup)!=m*degree(a.subgroup&b.subgroup))continue;
        counts.screened++;auto p=a.piv;int rank=a.rank;
        for(Mask w:b.piv){
            if(insert(p,w))rank++;
            if(rank>maxRank)break;
        }
        if(rank>maxRank)continue;
        counts.qualified++;PhysicalTest test(g,a.support,b.support);
        if(!test.witness()){cerr<<"Unresolved group size "<<m<<"\n";exit(1);}
        counts.witnessed++;
    }
}
void groups(int remaining,int divisor,vector<int>& fs,Stats& result){
    if(remaining==1){inspect(fs,result);return;}
    for(int d=max(2,divisor);d<=remaining;d++)if(d%divisor==0&&remaining%d==0){
        fs.push_back(d);groups(remaining/d,d,fs,result);fs.pop_back();
    }
}
int main(){
    Stats result;for(int m=1;m<=113;m++){vector<int> factors;groups(m,1,factors,result);}
    cout<<"Groups "<<result.groups<<" supports "<<result.supports<<" connected pairs tested "<<result.screened
        <<" qualifying "<<result.qualified<<" with a physical logical through six "<<result.witnessed<<"\n";
    assert(result.qualified==4091 && result.witnessed==4091);
}
'''

def verify_three_term_census():
    import shutil
    import subprocess
    import tempfile
    compiler = shutil.which('c++') or shutil.which('g++') or shutil.which('clang++')
    if not compiler:
        raise RuntimeError('A C++17 compiler is required to check the complete three-term census.')
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'verify_three_plus_three.cpp'
        executable = Path(tmp) / 'verify_three_plus_three'
        source.write_text(CPP_SOURCE)
        subprocess.run([compiler,'-std=c++17','-O3',str(source),'-o',str(executable)],check=True)
        subprocess.run([str(executable)],check=True)

if __name__=='__main__':
    main()
    verify_three_term_census()
