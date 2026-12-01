# -*- coding: utf-8 -*-
# # A sharp distance ceiling for symmetric CSS codes with three checks per column
# 
# Let H be any binary matrix. Use its rows as both X and Z checks of a CSS code on N data qubits. Suppose HHᵀ = 0, every column contains exactly three ones and every row has weight at most six. Redundant rows, nonmanifold incidences, repeated columns and disconnected inputs are allowed. Empty rows can be dropped. Let K = N − 2 rank H. Minimum distance D is the least weight in ker H outside row H, for K > 0.
# 
# **Theorem.** If K/N ≥ 3/20, then D ≤ 4. The explicit 18-qubit example in triangular_records.json has K = 4 and D = 4. The bound remains valid after a permutation of qubits or independent one-qubit Clifford changes of Pauli coordinates. It assumes the same binary incidence matrix in the two sectors.
# 
# **Two further consequences.** At any fixed positive rate, D ≤ 2N/K. At rate at least 3/20, at least ⌈N/1960⌉ disjoint, independent logical masks of weight at most four exist in each pure sector. This implies a vanishing probability of recovering the entire unknown logical block from direct final-basis readout at any fixed independent readout-flip probability between zero and one half. The finite constant is conservative.
# 
# ## From a parity matrix to closed surfaces
# 
# Make a triangle for each column, with its three vertices labeled by its distinct row indices. For every pair of labels, HHᵀ = 0 gives an even number of triangle sides with those endpoints. Pair the sides arbitrarily, identifying equally labeled corners. Split each original vertex label into its separate link cycles. The link of a split vertex is a cycle because each incident triangle contributes a link edge and each glued side pairs two ends. A link has at least two edges. A one-edge link would identify the two different neighbor labels of its triangle.
# 
# The result is a disjoint collection of closed triangulated surfaces, allowing parallel edges and two-edge links. Each split star is the set of triangular data qubits touching its vertex. Two different split stars overlap evenly because every side between them belongs to a pair of triangles. The original star is the disjoint sum of its split stars. Its weight is even and at most six. Its odd pieces, if any, are exactly two stars of degree three. Every other piece has degree two, four or six.
# 
# Write E for the span of all even split stars, H₀ for the span of the original rows made entirely from even pieces, and s = dim E − dim H₀. Different odd stars are orthogonal and each has self-dot-product one. Hence they are linearly independent from each other and E. An original row containing odd stars is the sum of one matched pair. If s > 0 a two-site even split star lies outside H. Indeed an unsplit even star belongs to H, and every nontrivial even partition is 2+2, 2+4 or 2+2+2. If every two-site piece lies in H, the original rows also recover each four-site piece. All even stars commute with the original rows. An absent two-site piece is a logical operator.
# 
# ## The protected logicals on one component
# 
# On a surface component let t be its number of faces, v its vertex count, o its odd star count, V its vertex-by-triangle matrix, r = v − rank V and Eᵢ the even-star span. The t data coordinates on different components are disjoint. Since 3t/2 sides were glued, χ = v − t/2. Each vertex has degree at most six, hence 6χ = Σ(6 − degree) ≥ 3o. This gives χ ≥ 0 and o ≤ 2χ. A closed connected surface has χ ≤ 2. The number o is even.
# 
# Assigning a binary coefficient to each vertex gives a relation among the stars if its sum on each triangle is zero. Across a shared edge the two known endpoint values determine the next triangle. Connectivity of the dual graph gives r ≤ 2. A nonzero relation has exactly two ones on every triangle. Each odd vertex has relation coefficient zero, as can be seen by dotting the zero vector with its odd star.
# 
# Bare pure logicals supported in the component can be chosen from ker V modulo Eᵢ. Their number of independent binary coordinates is
# 
#     kᵢ = t − 2 rank V + o = −2χ + o + 2r ∈ {0, 2, 4}.
# 
# Representatives chosen outside Eᵢ remain nontrivial in the original code. An original stabilizer meeting an odd star with odd parity must contain its matched original row, while a bare word meets every odd star evenly. Its intersection with the bare space is therefore contained in the span of even stars. More explicitly, adding the contributions over components gives
# 
#     K = Σ kᵢ + 2s.
# 
# If s = 0 the original logical space in a pure sector is exactly the direct sum of those quotients. Any centralizer has equal pairing with the two odd stars of each matched pair. Adding that original stabilizer when the common pairing is one makes both pairings zero.
# 
# For kᵢ > 0 we have r > 0. Every triangle then touches even vertices in a nonzero relation, so the even stars collectively cover every site. A uniformly random representative of any nonzero bare coset has average weight t/2. Consequently there is a bare logical of weight at most t/2. If s = 0 some component has kᵢ/t ≥ K/N. As kᵢ ≤ 4, this proves D ≤ 2N/K. The case s > 0 has D ≤ 2.
# 
# ## The two small-component cases at 15 percent
# 
# For s = 0, choose a component encoding at least 3/20 per physical site. Every bare vector has even weight since the sum of all split stars is all ones. A distance above four would thus require distance at least six.
# 
# **Two protected qubits.** Here t is even and t ≤ 12. Choose pivot positions for Eᵢ and clear them in each bare coset. This produces a binary linear two-dimensional code of length t − dim Eᵢ = (t+2+o)/2. Its three nonzero words have total weight at most twice this length, since any active coordinate occurs in two of the three words. A minimum weight of six needs length at least nine. Thus t = 12 and o = 4 are necessary, because o ≤ 4.
# 
# In that remaining case χ = 2, r = 1, and the component has four odd vertices of degree three and four even vertices of degree six. The relation hits two even vertices per triangle, and its 24 incidences require all four even vertices. Each triangle now has one odd and two even vertices. At each odd vertex the three-cycle link gives three distinct even neighbors. Each even vertex belongs to three such links, as it contributes twice within a link. Each of the four triples therefore omits a different even vertex. This is the single stellar-tetrahedron incidence matrix up to labels. Its explicitly checked bare logical has support [1,2,9,10] in the zero-based numbering of triangular_records.json. The direct check computes a zero syndrome and a nonzero remainder modulo Eᵢ.
# 
# **Four protected qubits.** The formula for kᵢ forces r = 2 and o = 2χ. The two independent relations restrict to a basis of the even-sum vectors on every triangle, because restriction to one triangle is injective. Their value pair colors each vertex with one of three nonzero pairs. Odd vertices would have both coefficients zero. Thus o = χ = 0 and the degrees are all six. Each triangle sees all three colors. It follows that t is divisible by six and t ≤ 24. The possible t are 6, 12, 18 and 24.
# 
# Across each side of a triangle, glue to the unique adjacent triangle. Group these side matchings by the opposite vertex color. Any two matchings form disjoint six-cycles because their alternating components are the links around vertices of the third color. Relabel the triangle indices to put the first two matchings into consecutive six-cycles. The third matching must join each triple of pairs of the first matching into an alternating six-cycle. The exact enumerator selects every partition into such triples and all eight matchings on each triple. It rejects a second-plus-third component as soon as it exceeds six sites or closes at another size. Both conditions persist after further matchings are added. It then checks connectivity, binary rank and every weight-two or weight-four candidate until it finds a nontrivial logical. All inputs in this case are covered. The records count labeled matchings of the unfixed color, so they include isomorphic copies.
# 
# | Triangles | Completions including disconnected graphs | Connected | Distance 2 | Distance 4 |
# | ---: | ---: | ---: | ---: | ---: |
# | 6 | 4 | 4 | 4 | 0 |
# | 12 | 88 | 72 | 72 | 0 |
# | 18 | 2,080 | 1,152 | 1,080 | 72 |
# | 24 | 77,440 | 36,288 | 23,328 | 12,960 |
# 
# A second implementation builds finite quotients of the equilateral triangle tiling on the torus and Klein bottle. It enumerates color-preserving translation lattices and fixed-point-free glide actions and computes the entire bare quotient by binary elimination and Gray-code enumeration. It also finds only distances two and four at these component sizes. The combinatorial matching census above suffices for the theorem.
# 
# ## Independent, disjoint four-site errors
# 
# Call a protected component small when kᵢ = 2 with t ≤ 12 or kᵢ = 4 with t ≤ 24. Each supplies a bare logical of weight at most four by the same local arguments. For any other component kᵢ/t ≤ 1/7. For kᵢ = 2 the next even size is 14, and for kᵢ = 4 the next multiple of six is 30. If there are c small components, K − N/7 ≤ 2s + 4c.
# 
# In the original matrix the two-site even stars span s independent logical directions modulo H. This follows by clearing their larger complementary pieces with the original rows. Select s independent two-site stars. Each site belongs to at most three split stars and each chosen star conflicts with at most four others. A greedy subcollection has at least s/5 disjoint masks. The other option takes one logical from each of the c small components. Disjoint component representatives are independent modulo original stabilizers because each lies outside its local Eᵢ, and any combination of matched odd pairs has an odd-star syndrome unless it is zero. Choosing the larger option gives at least
# 
#     max(s/5,c) ≥ (K − N/7)/14 ≥ N/1960
# 
# independent disjoint masks at the target rate.
# 
# For uniform unknown logical data in one basis, suppose each physical data readout flips independently with probability p ≤ 1/2. A genie can reveal all other faults and, on each disjoint mask, the readout pattern modulo a complete flip of that mask. Toggling a mask is undetectable by the stabilizers and changes an independent logical readout. More explicitly, an ideal CSS basis measurement is uniform on the classical words for the encoded message. Adding a pure logical mask permutes those disjoint message cosets. The uniform message prior is invariant under this action. Thus even with the genie, maximum-likelihood success for the selected independent ambiguities is a product. On a mask of size w the error probability is the upper half of a binomial(w,p) tail with half weight at a tie. For w ≤ 4 it is at least 3p² − 2p³. The probability of recovering the whole logical block is therefore at most
# 
#     [1 − (3p² − 2p³)]^ceil(N/1960).
# 
# This addresses independent final data readout on this physical encoding with earlier stabilizer information available. The rate refers to encoded qubits per data qubit. A different final logical-readout protocol needs its own analysis.
# 
# ## Replay and sources
# 
# Run `python verify.py --full` and `python readout.py` in this directory. The first command uses Python 3.10 or newer and a C++17 compiler. Without `--full` it runs the independent geometric census, the stellar calculation, the sharp example, and triangle splitting on 360 deterministic randomized pairings plus five structured examples. The readout program checks 28 exact rational probability sums.
# 
# The triangle description is related to the usual two-dimensional color code. The theorem starts directly from a binary parity matrix and includes split stars and unrelated odd pieces joined by one physical check. Bombin and Martin-Delgado give the color-code background. Wang and coauthors give general results for other small generator weights. [Color codes](https://arxiv.org/abs/quant-ph/0605138) · [Check-weight-constrained quantum codes](https://arxiv.org/abs/2601.15446)
# 

# This public evidence file contains the proof, the complete replay and the input data.
# Read it directly. Run it with Python 3.10 or newer to verify the indicated certificates.
# Use --full for the additional enumerations. All generated work is temporary.
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

RUNS = [['verify.py'], ['readout.py']]
FULL_RUNS = [['verify.py', '--full']]
INDEX = {'flat_census.py': ('utf8', 'dcb722ecf7b74dbe55c4b6ba265dce2f8375b8d15bcb0b72928f529ce3f10bab', 4394), 'flat_matchings.cpp': ('utf8', 'c4e8f05f7fbb387b7180aac1a393a13c3c9e86ed68621a1166d04780bb3dc588', 4155), 'matching_counts.txt': ('utf8', '9a9d46c6c323af1831ae96d81022a2f1c741ac2d5c6cd416bb0dc456b2c6d743', 72), 'readout.py': ('utf8', '3a97787470f9cb543bf085db239f48bc9de68867a21788200c0f17ea7f035603', 1344), 'triangles.py': ('utf8', 'd01989b39d33a1985ac8a829932f08e2f18c2775ffd41718948ce559db61ad6d', 5722), 'triangular_records.json': ('utf8', '97d076213b39988efb7a2c9e93545216afa74359c754ae841bcdf393284f9bb7', 4032), 'verify.py': ('utf8', '5a4ef4782ff3e834d5888b9f5cd0181b16604ef1a0a649c01cec1323a2fb4525', 6616)}

def restore(root):
    items = {}
    current = None
    for line in Path(__file__).read_text(encoding="utf-8").splitlines(keepends=True):
        if line.startswith("# BEGIN MEMBER  "):
            current = line.rstrip("\r\n").split("  ",1)[1]
            assert current in INDEX and current not in items
            items[current] = []
        elif line.startswith("# END MEMBER") and current is not None:
            current = None
        elif current is not None:
            assert line.startswith("#|")
            items[current].append(line[2:])
    assert set(items) == set(INDEX)
    for name, lines in items.items():
        mode, digest, size = INDEX[name]
        unit = Path(name)
        assert len(unit.parts)>0 and not unit.is_absolute() and '..' not in unit.parts
        body = ''.join(lines)
        raw = bytes.fromhex(body) if mode=='hex' else body.encode('utf-8')[:size]
        assert len(raw)==size and hashlib.sha256(raw).hexdigest()==digest, name
        path=root/unit
        path.parent.mkdir(exist_ok=True,parents=True)
        path.write_bytes(raw)

def main():
    opts=argparse.ArgumentParser()
    opts.add_argument('--full',action='store_true')
    args=opts.parse_args()
    with tempfile.TemporaryDirectory() as td:
        root=Path(td)
        restore(root)
        for rel,*arguments in RUNS + (FULL_RUNS if args.full else []):
            program=root/rel
            subprocess.run([sys.executable,str(program),*arguments],cwd=program.parent,
                           env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1'),check=True)
    print('Public certificate replay passed.')

if __name__=='__main__':main()


# BEGIN MEMBER  flat_census.py
#|"""Enumerate all color-preserving flat triangular quotients up to a chosen size."""
#|import argparse
#|import json
#|from collections import Counter
#|from functools import lru_cache
#|from triangles import rows_of, basis, shortest_bare
#|
#|I=(1,0,0,1)
#|ROT=(0,-1,1,1)
#|SWAP=(0,1,1,0)
#|
#|def transform(A,u):
#|    return A[0]*u[0]+A[1]*u[1], A[2]*u[0]+A[3]*u[1]
#|
#|def compose(A,B):
#|    x,z=transform(A,(B[0],B[2]))
#|    y,w=transform(A,(B[1],B[3]))
#|    return x,y,z,w
#|
#|def plus(a,b):
#|    return a[0]+b[0], a[1]+b[1]
#|
#|def color(u):
#|    return (u[0]-u[1])%3
#|
#|def triangular_quotients(target):
#|    """First return torus quotients, then all possible Klein quotient presentations."""
#|    for klein in (False,True):
#|        index = target if klein else target//2
#|        if not klein and target%2:continue
#|        for a in range(1,index+1):
#|            if index%a:continue
#|            b=index//a
#|            for s in range(a):
#|                if color((a,0)) or color((s,b)):continue
#|                def reduce(u):
#|                    q,j=divmod(u[1],b)
#|                    return ((u[0]-q*s)%a,j)
#|                vertices=[(i,j) for j in range(b) for i in range(a)]
#|                tri0=lambda u,f: ([u,plus(u,(1,0)),plus(u,(0,1))] if not f else
#|                                  [plus(u,(1,0)),plus(u,(0,1)),plus(u,(1,1))])
#|                faces=[(u,f) for u in vertices for f in (0,1)]
#|                def reduce_face(corners):
#|                    origin=tuple(min(v[i] for v in corners) for i in (0,1))
#|                    f=int(origin not in corners)
#|                    assert set(tri0(origin,f))==set(corners)
#|                    return reduce(origin),f
#|                def triangle(u,f,vertex_map):
#|                    return tuple(vertex_map[reduce(v)] for v in tri0(u,f))
#|                if not klein:
#|                    vertex_map={v:i for i,v in enumerate(vertices)}
#|                    yield (a,b,s,'torus'),[triangle(u,f,vertex_map) for u,f in faces]
#|                    continue
#|                G=I
#|                for rot in range(6):
#|                    A=compose(G,SWAP)
#|                    G=compose(G,ROT)
#|                    if any(color(transform(A,v))!=color(v) for v in [(1,0),(0,1)]):continue
#|                    if any(reduce(transform(A,v))!=(0,0) for v in [(a,0),(s,b)]):continue
#|                    for offset in vertices:
#|                        if color(offset) or reduce(plus(transform(A,offset),offset))!=(0,0):continue
#|                        image=lambda u:plus(transform(A,u),offset)
#|                        vertices_to={u:reduce(image(u)) for u in vertices}
#|                        if any(v==u for u,v in vertices_to.items()):continue
#|                        assert all(vertices_to[v]==u for u,v in vertices_to.items())
#|                        orbit={u:min(u,v) for u,v in vertices_to.items()}
#|                        ids={u:i for i,u in enumerate(sorted(set(orbit.values())))}
#|                        vertex_map={u:ids[o] for u,o in orbit.items()}
#|                        ff={face:reduce_face(list(map(image,tri0(*face)))) for face in faces}
#|                        assert all(ff[v]==u and u!=v for u,v in ff.items())
#|                        yield (a,b,s,'Klein',rot,offset),[triangle(u,f,vertex_map) for u,f in faces if (u,f)<ff[u,f]]
#|
#|@lru_cache(maxsize=None)
#|def exact(n, masks):
#|    return shortest_bare(masks,masks,n)[0]
#|
#|def census(limit=24):
#|    report={}
#|    for target in range(6,limit+1,6):
#|        records=[]
#|        for label,tri in triangular_quotients(target):
#|            n=len(tri)
#|            assert n==target
#|            masks=tuple(sorted(rows_of(tri).values()))
#|            assert all(x.bit_count()==6 for x in masks)
#|            assert all((x&y).bit_count()%2==0 for x in masks for y in masks)
#|            assert n-2*len(basis(masks))==4
#|            d=exact(n,masks)
#|            records.append({'quotient':label,'distance':d})
#|        report[target]=records
#|    return report
#|
#|if __name__=='__main__':
#|    arg=argparse.ArgumentParser()
#|    arg.add_argument('--limit',type=int,default=24)
#|    arg.add_argument('--records',action='store_true')
#|    options=arg.parse_args()
#|    r=census(options.limit)
#|    if options.records:
#|        print(json.dumps(r,indent=2))
#|    else:
#|        for n,rows in r.items():
#|            for typ in ('torus','Klein'):
#|                print(n,typ,dict(sorted(Counter(a['distance'] for a in rows if a['quotient'][3]==typ).items())))
#|
#|
# END MEMBER
# BEGIN MEMBER  flat_matchings.cpp
#|// Exhaust all flat tricolored triangle complexes through 24 physical sites.
#|// Fix the two edge matchings around one color. The third matching is unknown.
#|#include <algorithm>
#|#include <array>
#|#include <cassert>
#|#include <cstdint>
#|#include <iostream>
#|#include <vector>
#|using Word=uint32_t;
#|struct Census {
#|    int n,m,base[3][24]{},hd[24]{};
#|    uint64_t first=0, accepted=0, connected=0, histogram[5]{};
#|    explicit Census(int count): n(count),m(count/2) {
#|        for (int i=0;i<n;i++){base[0][i]=i^1;base[1][i]=(i%6==0?i+5:(i%6==5?i-5:((i%2)?i+1:i-1)));base[2][i]=-1;}
#|    }
#|    int cycles(int a,int b, Word* rows,bool require_six){
#|        Word unseen=(Word(1)<<n)-1; int count=0;
#|        while(unseen){
#|            int q=__builtin_ctz(unseen),u=q,mode=0;Word row=0;
#|            do{row|=Word(1)<<u;u=base[mode?b:a][u];mode^=1;}while(u!=q);
#|            if(require_six && __builtin_popcount(row)!=6)return -1;
#|            if(rows)rows[count]=row;
#|            unseen &= ~row;count++;
#|        }
#|        return count;
#|    }
#|    bool small_cycles_can_finish(){
#|        Word seen=0;
#|        for(int i=0;i<n;i++)if(!(seen>>i&1u)){
#|            std::array<int,24> todo{};todo[0]=i;int size=1,at=0;bool open=false;
#|            seen|=Word(1)<<i;
#|            while(at<size){
#|                int u=todo[at++];
#|                for(int j=1;j<=2;j++){
#|                    int v=base[j][u];if(v<0){open=true;continue;}
#|                    Word bit=Word(1)<<v;if(!(seen&bit)){seen|=bit;todo[size++]=v;}
#|                }
#|            }
#|            if(size>6||(!open&&size!=6))return false;
#|        }
#|        return true;
#|    }
#|    void verify_code(){
#|        accepted++;
#|        Word front=1,visited=1;
#|        while(front){
#|            int i=__builtin_ctz(front);front &= front-1;
#|            for(int a=0;a<3;a++){Word v=Word(1)<<base[a][i];if(!(visited&v)){visited|=v;front|=v;}}
#|        }
#|        if(__builtin_popcount(visited)!=n)return;
#|        connected++;
#|        Word rows[12]{},piv[24]{};int cnt=0,rank=0;
#|        for(int a=0;a<3;a++){
#|            int k=cycles(a,(a+1)%3,rows+cnt,true);
#|            assert(k==n/6);cnt+=k;
#|        }
#|        for(int i=0;i<cnt;i++){
#|            Word v=rows[i];
#|            for(int j=i;j<cnt;j++)assert(!__builtin_parity(v&rows[j]));
#|            while(v){
#|                int l=31-__builtin_clz(v);
#|                if(!piv[l]){piv[l]=v;rank++;break;}
#|                v^=piv[l];
#|            }
#|        }
#|        assert(n-2*rank==4);
#|        auto is_logical=[&](Word v){
#|            for(int i=0;i<cnt;i++)if(__builtin_parity(v&rows[i]))return false;
#|            while(v){int l=31-__builtin_clz(v);if(!piv[l])return true;v^=piv[l];}
#|            return false;
#|        };
#|        for(int w: {2,4}){
#|            // Gosper's recurrence enumerates all subsets of this size.
#|            for(Word b=(Word(1)<<w)-1,lim=Word(1)<<n;b<lim;){
#|                if(is_logical(b)){histogram[w]++;return;}
#|                Word bottom=b&(-b),next=b+bottom;
#|                b=next|(((next^b)>>2)/bottom);
#|            }
#|        }
#|        std::cerr<<"counterexample at size "<<n<<"\n";std::abort();
#|    }
#|    void grow(Word rem){
#|        if(!rem){first++;verify_code();return;}
#|        int i=__builtin_ctz(rem);
#|        for(int j=i+1;j<m;j++)if(rem>>j&1u){
#|            for(int k=j+1;k<m;k++)if(rem>>k&1u){
#|                int tri[3]={i,j,k};
#|                Word rest=rem ^ (Word(1)<<i) ^ (Word(1)<<j) ^ (Word(1)<<k);
#|                for(int mask=0;mask<8;mask++){
#|                    for(int h=0;h<3;h++){
#|                        int l=2*tri[h]+((mask>>h)&1);
#|                        int r=2*tri[(h+1)%3]+1-((mask>>((h+1)%3))&1);
#|                        base[2][l]=r;base[2][r]=l;
#|                    }
#|                    if(small_cycles_can_finish())grow(rest);
#|                    for(int h:tri){base[2][2*h]=base[2][2*h+1]=-1;}
#|                }
#|            }
#|        }
#|    }
#|    void run(){
#|        grow((Word(1)<<m)-1);
#|        assert(accepted&&histogram[2]+histogram[4]==connected);
#|        std::cout<<n<<" "<<accepted<<" "<<connected<<" "<<histogram[2]<<" "<<histogram[4]<<std::endl;
#|    }
#|};
#|int main(){for(int n:{6,12,18,24})Census(n).run();}
#|
#|
# END MEMBER
# BEGIN MEMBER  matching_counts.txt
#|6 4 4 4 0
#|12 88 72 72 0
#|18 2080 1152 1080 72
#|24 77440 36288 23328 12960
#|
# END MEMBER
# BEGIN MEMBER  readout.py
#|"""Enumerate genie-aided readout on disjoint independent logical masks."""
#|from fractions import Fraction
#|from itertools import product
#|from math import comb
#|import json
#|
#|
#|def ambiguity(w,p):
#|    return sum(Fraction(comb(w,k))*p**k*(1-p)**(w-k) for k in range(w+1) if 2*k>w) + (Fraction(comb(w,w//2),2)*p**(w//2)*(1-p)**(w//2) if not w%2 else 0)
#|
#|
#|def enumerated(widths,p):
#|    total=sum(widths);groups={}
#|    for word in range(1<<total):
#|        # Give the channel decoder every error up to a complement on each group.
#|        key=[];start=0
#|        for w in widths:
#|            mask=(1<<w)-1
#|            b=(word>>start)&mask
#|            key.append(min(b,b^mask));start+=w
#|        wt=word.bit_count()
#|        prob=p**wt*(1-p)**(total-wt)
#|        groups[tuple(key)]=max(groups.get(tuple(key),0),prob)
#|    return sum(groups.values())
#|
#|
#|def main():
#|    count=0
#|    for p in [Fraction(1,100),Fraction(1,10),Fraction(2,5),Fraction(1,2)]:
#|        assert ambiguity(4,p)==3*p**2-2*p**3
#|        for widths in [(w,) for w in range(1,5)]+[(2,4),(4,4),(2,2,4)]:
#|            a=enumerated(widths,p)
#|            pred=1
#|            for w in widths:pred*=1-ambiguity(w,p)
#|            assert a==pred and a<=(1-ambiguity(4,p))**len(widths)
#|            count+=1
#|    print('Verified',count,'exact rational readout-channel sums.')
#|
#|
#|if __name__=='__main__':main()
#|
#|
# END MEMBER
# BEGIN MEMBER  triangles.py
#|"""Split a symmetric CSS matrix with three incidences per column into triangle surfaces.
#|
#|Input triangles are the triples of row indices incident on each data qubit.
#|Rows may be dependent, and distinct triangles may have identical labels.
#|"""
#|from collections import Counter, defaultdict
#|from itertools import combinations
#|import random
#|
#|
#|def basis(words):
#|    pivots = {}
#|    for word in words:
#|        while word:
#|            p = word.bit_length() - 1
#|            if p in pivots:
#|                word ^= pivots[p]
#|            else:
#|                pivots[p] = word
#|                break
#|    return pivots
#|
#|
#|def remainder(word, pivots):
#|    for pivot in sorted(pivots, reverse=True):
#|        if (word >> pivot) & 1:
#|            word ^= pivots[pivot]
#|    return word
#|
#|
#|def nullspace(rows, n):
#|    pivots = basis(rows)
#|    result = []
#|    for i in range(n):
#|        if i in pivots:
#|            continue
#|        word = 1 << i
#|        for p in sorted(pivots):
#|            if (word & pivots[p]).bit_count() % 2:
#|                word |= 1 << p
#|        assert not any((word & row).bit_count() % 2 for row in rows)
#|        result.append(word)
#|    return result
#|
#|
#|def shortest_bare(rows, even, n):
#|    """Exact minimum of ker(rows) outside even-star span, enumerated in Gray order."""
#|    ker = nullspace(rows, n)
#|    pivot = basis(even)
#|    if len(ker) == len(pivot):
#|        return None
#|    tags = [remainder(x, pivot) for x in ker]
#|    word = tag = 0
#|    smallest = n+1
#|    witness = None
#|    for i in range(1, 1 << len(ker)):
#|        j = (i & -i).bit_length()-1
#|        word ^= ker[j]
#|        tag ^= tags[j]
#|        weight = word.bit_count()
#|        if tag and weight < smallest:
#|            smallest = weight
#|            witness = word
#|    assert witness is not None and remainder(witness, pivot)
#|    return (smallest,witness)
#|
#|
#|class DisjointSets:
#|    def __init__(self, n):
#|        self.p = list(range(n))
#|
#|    def root(self, x):
#|        while self.p[x] != x:
#|            self.p[x] = self.p[self.p[x]]
#|            x = self.p[x]
#|        return x
#|
#|    def join(self, x, y):
#|        self.p[self.root(x)] = self.root(y)
#|
#|
#|def rows_of(triangles):
#|    masks = {}
#|    for i, triangle in enumerate(triangles):
#|        assert len(set(triangle)) == len(triangle) == 3
#|        for vertex in triangle:
#|            masks[vertex] = masks.get(vertex, 0) | (1 << i)
#|    return masks
#|
#|
#|def analyze(triangles, seed=None, exact_small=True):
#|    n = len(triangles)
#|    raw = rows_of(triangles)
#|    raw_basis = basis(raw.values())
#|    assert all(mask.bit_count() in (2,4,6) for mask in raw.values())
#|    assert all((left & right).bit_count()%2==0 for left,right in combinations(raw.values(),2))
#|    raw_k = n - 2*len(raw_basis)
#|    fan = defaultdict(list)
#|    index = {}
#|    for i, tri in enumerate(triangles):
#|        for pos, label in enumerate(tri):
#|            index[i,label] = 3*i+pos
#|        for a,b in combinations(sorted(tri),2):
#|            fan[a,b].append(i)
#|    corners, faces = DisjointSets(3*n), DisjointSets(n)
#|    rng = random.Random(seed)
#|    for (a,b), items in sorted(fan.items()):
#|        assert len(items)%2 == 0
#|        if seed is not None:
#|            rng.shuffle(items)
#|        for i,j in zip(items[::2],items[1::2]):
#|            faces.join(i,j)
#|            corners.join(index[i,a],index[j,a])
#|            corners.join(index[i,b],index[j,b])
#|    surface = defaultdict(list)
#|    for i in range(n):
#|        surface[faces.root(i)].append(i)
#|    records = []
#|    missing = []
#|    protected_total = 0
#|    expanded_even_rank = 0
#|    odd_total = 0
#|    for sites in surface.values():
#|        local = [tuple(corners.root(index[i,a]) for a in triangles[i]) for i in sites]
#|        v = rows_of(local)
#|        t = len(sites)
#|        assert t%2 == 0
#|        o = [x for x in v.values() if x.bit_count()%2]
#|        e = [x for x in v.values() if x.bit_count()%2==0]
#|        for x,y in combinations(v.values(),2):
#|            assert (x&y).bit_count()%2==0
#|        assert all(x.bit_count()==3 for x in o)
#|        rank = len(basis(v.values()))
#|        e_rank = len(basis(e))
#|        r = len(v)-rank
#|        chi = len(v)-t//2
#|        k = t - 2*rank+len(o)
#|        assert 0<=r<=2 and 0<=chi<=2
#|        assert len(o)<=2*chi and rank==e_rank+len(o)
#|        assert 6*chi==sum(6-word.bit_count() for word in v.values())
#|        assert k == -2*chi+len(o)+2*r and k in (0,2,4)
#|        if k:
#|            assert (0 if not e else __import__('functools').reduce(int.__or__,e))==(1<<t)-1
#|        if k==4:
#|            assert not o and chi==0 and all(x.bit_count()==6 for x in e)
#|        for word in e:
#|            expanded=sum(1<<q for j,q in enumerate(sites) if word>>j&1)
#|            if remainder(expanded,raw_basis):
#|                missing.append(expanded.bit_count())
#|        item=dict(triangles=t, vertices=len(v), odd=len(o), euler=chi, vertex_relations=r, protected_k=k)
#|        if exact_small and k and t<=30:
#|            item['bare_distance']=shortest_bare(list(v.values()), e, t)[0]
#|            if 20*k>=3*t:
#|                assert item['bare_distance']<=6
#|        records.append(item)
#|        protected_total+=k
#|        expanded_even_rank+=e_rank
#|        odd_total+=len(o)
#|    assert odd_total%2==0
#|    excess=expanded_even_rank+odd_total//2-len(raw_basis)
#|    assert excess>=0 and raw_k==protected_total+2*excess
#|    assert bool(missing)==bool(excess)
#|    if excess:
#|        assert min(missing)==2
#|    result=dict(n=n,k=raw_k,extra_even_dimensions=excess,surfaces=sorted(records,key=lambda a:tuple(a.values())))
#|    if raw_k and exact_small and n<=26:
#|        result['original_distance']=shortest_bare(list(raw.values()),list(raw.values()),n)[0]
#|        if 20*raw_k>=3*n:
#|            assert result['original_distance']<=6
#|    return result
#|
#|
# END MEMBER
# BEGIN MEMBER  triangular_records.json
#|{
#|  "component_examples": {
#|    "doubled_columns": {
#|      "qubits": 12,
#|      "k": 4,
#|      "d": 2,
#|      "distinct_split_profiles": 8,
#|      "even_rank_excess_range": [
#|        0,
#|        2
#|      ]
#|    },
#|    "two_tetrahedra": {
#|      "qubits": 8,
#|      "k": 0,
#|      "d": null,
#|      "distinct_split_profiles": 8,
#|      "even_rank_excess_range": [
#|        0,
#|        0
#|      ]
#|    },
#|    "octahedron": {
#|      "qubits": 8,
#|      "k": 0,
#|      "d": null,
#|      "distinct_split_profiles": 1,
#|      "even_rank_excess_range": [
#|        0,
#|        0
#|      ]
#|    },
#|    "torus18": {
#|      "qubits": 18,
#|      "k": 4,
#|      "d": 4,
#|      "distinct_split_profiles": 1,
#|      "even_rank_excess_range": [
#|        0,
#|        0
#|      ]
#|    },
#|    "two_stellar_tetrahedra": {
#|      "qubits": 24,
#|      "k": 4,
#|      "d": 4,
#|      "distinct_split_profiles": 1,
#|      "even_rank_excess_range": [
#|        0,
#|        0
#|      ]
#|    }
#|  },
#|  "random_pairings": {
#|    "pairings": 360,
#|    "with_missing_even_stars": 176,
#|    "with_protected_surface": 16
#|  },
#|  "stellar": {
#|    "t": 12,
#|    "k": 2,
#|    "bare_distance": 4,
#|    "quad": [
#|      1,
#|      2,
#|      9,
#|      10
#|    ],
#|    "face_triples": [
#|      [
#|        1,
#|        2,
#|        4
#|      ],
#|      [
#|        1,
#|        3,
#|        4
#|      ],
#|      [
#|        2,
#|        3,
#|        4
#|      ],
#|      [
#|        0,
#|        2,
#|        5
#|      ],
#|      [
#|        0,
#|        3,
#|        5
#|      ],
#|      [
#|        2,
#|        3,
#|        5
#|      ],
#|      [
#|        0,
#|        1,
#|        6
#|      ],
#|      [
#|        0,
#|        3,
#|        6
#|      ],
#|      [
#|        1,
#|        3,
#|        6
#|      ],
#|      [
#|        0,
#|        1,
#|        7
#|      ],
#|      [
#|        0,
#|        2,
#|        7
#|      ],
#|      [
#|        1,
#|        2,
#|        7
#|      ]
#|    ]
#|  },
#|  "geometric_flat_census": {
#|    "6": {
#|      "torus": {
#|        "2": 1
#|      },
#|      "Klein": {
#|        "2": 3
#|      }
#|    },
#|    "12": {
#|      "torus": {
#|        "2": 3
#|      },
#|      "Klein": {
#|        "2": 9
#|      }
#|    },
#|    "18": {
#|      "torus": {
#|        "2": 3,
#|        "4": 1
#|      },
#|      "Klein": {
#|        "2": 12
#|      }
#|    },
#|    "24": {
#|      "torus": {
#|        "2": 3,
#|        "4": 4
#|      },
#|      "Klein": {
#|        "2": 15,
#|        "4": 6
#|      }
#|    }
#|  },
#|  "sharp_example": {
#|    "n": 18,
#|    "k": 4,
#|    "distance": 4,
#|    "X_checks": [
#|      [
#|        0,
#|        4,
#|        5,
#|        12,
#|        13,
#|        17
#|      ],
#|      [
#|        0,
#|        1,
#|        2,
#|        13,
#|        14,
#|        15
#|      ],
#|      [
#|        0,
#|        1,
#|        5,
#|        6,
#|        10,
#|        11
#|      ],
#|      [
#|        1,
#|        2,
#|        3,
#|        6,
#|        7,
#|        8
#|      ],
#|      [
#|        2,
#|        3,
#|        4,
#|        15,
#|        16,
#|        17
#|      ],
#|      [
#|        3,
#|        4,
#|        5,
#|        8,
#|        9,
#|        10
#|      ],
#|      [
#|        6,
#|        7,
#|        11,
#|        12,
#|        16,
#|        17
#|      ],
#|      [
#|        7,
#|        8,
#|        9,
#|        12,
#|        13,
#|        14
#|      ],
#|      [
#|        9,
#|        10,
#|        11,
#|        14,
#|        15,
#|        16
#|      ]
#|    ],
#|    "Z_checks": [
#|      [
#|        0,
#|        4,
#|        5,
#|        12,
#|        13,
#|        17
#|      ],
#|      [
#|        0,
#|        1,
#|        2,
#|        13,
#|        14,
#|        15
#|      ],
#|      [
#|        0,
#|        1,
#|        5,
#|        6,
#|        10,
#|        11
#|      ],
#|      [
#|        1,
#|        2,
#|        3,
#|        6,
#|        7,
#|        8
#|      ],
#|      [
#|        2,
#|        3,
#|        4,
#|        15,
#|        16,
#|        17
#|      ],
#|      [
#|        3,
#|        4,
#|        5,
#|        8,
#|        9,
#|        10
#|      ],
#|      [
#|        6,
#|        7,
#|        11,
#|        12,
#|        16,
#|        17
#|      ],
#|      [
#|        7,
#|        8,
#|        9,
#|        12,
#|        13,
#|        14
#|      ],
#|      [
#|        9,
#|        10,
#|        11,
#|        14,
#|        15,
#|        16
#|      ]
#|    ],
#|    "X_logical": [
#|      0,
#|      11,
#|      15,
#|      17
#|    ],
#|    "Z_logical": [
#|      0,
#|      1,
#|      3,
#|      4
#|    ]
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  verify.py
#|"""Replay the triangular-column no-go theorem's finite checks. Uses only Python 3."""
#|import argparse
#|from collections import Counter
#|from itertools import combinations
#|import json
#|from pathlib import Path
#|import random
#|import shutil
#|import subprocess
#|import tempfile
#|
#|from flat_census import census,triangular_quotients
#|from triangles import analyze, basis, rows_of, shortest_bare
#|
#|ROOT = Path(__file__).resolve().parent
#|
#|
#|def spanning_examples():
#|    examples = {}
#|    # Double every data column of a cyclic three-incidence matrix. Its original
#|    # check labels identify stars which can be separated only after splitting.
#|    examples['doubled_columns'] = [tuple((i+k)%6 for k in range(3)) for i in range(6) for _ in range(2)]
#|    # Glue odd stars from different tetrahedra along check labels. Original rows
#|    # have size six and each of their two split pieces has odd size three.
#|    examples['two_tetrahedra'] = [tuple(x for x in range(4) if x!=i) for copy in range(2) for i in range(4)]
#|    # The original 4 vertex labels of one octahedron are not sufficient: keep
#|    # the two signed ends of each of its three coordinate axes as distinct labels.
#|    examples['octahedron'] = [(i,2+j,4+k) for i in range(2) for j in range(2) for k in range(2)]
#|    # Randomized edge pairings can change the surface decomposition of one
#|    # binary matrix. Test those choices with deterministic seeds below.
#|    examples['torus18'] = next(tri for label,tri in triangular_quotients(18) if label==(3,3,0,'torus'))
#|    # Four odd odd-star pairs join two stellar tetrahedra. The even cores retain
#|    # local bare logicals while the check labels join the physical Tanner graph.
#|    stellar=[]
#|    for copy in range(2):
#|        for omitted in range(4):
#|            for a,b in combinations([i for i in range(4) if i!=omitted],2):
#|                stellar.append((4*copy+a,4*copy+b,8+omitted))
#|    examples['two_stellar_tetrahedra']=stellar
#|    return examples
#|
#|
#|def analyze_many():
#|    examples = spanning_examples()
#|    aggregate = {}
#|    for name, triangles in examples.items():
#|        profiles=[]
#|        for seed in [None,*range(12)]:
#|            profiles.append(analyze(triangles,seed))
#|        assert len({r['k'] for r in profiles})==1
#|        assert len({r.get('original_distance') for r in profiles})==1
#|        aggregate[name] = {'qubits':len(triangles),'k':profiles[0]['k'],
#|                           'd':profiles[0].get('original_distance'),
#|                           'distinct_split_profiles':len(set(json.dumps(r['surfaces'],sort_keys=True) for r in profiles)),
#|                           'even_rank_excess_range':[min(r['extra_even_dimensions'] for r in profiles),max(r['extra_even_dimensions'] for r in profiles)]}
#|    return aggregate
#|
#|
#|def random_paired():
#|    # Incidence of an arbitrary cubic bipartite multigraph, with each column
#|    # duplicated. Allow singular presentations and reject repeats inside a column.
#|    rng=random.Random(1549)
#|    tested=0; had_excess=0; had_protected=0
#|    for count in (4,5,6,7,8,9):
#|        for _ in range(20):
#|            perms=[]
#|            for j in range(3):
#|                while True:
#|                    x=list(range(count));rng.shuffle(x)
#|                    if all(x[i] not in [p[i] for p in perms] for i in range(count)):
#|                        perms.append(x);break
#|            tris=[tuple(p[i] for p in perms) for i in range(count) for _ in range(2)]
#|            for _ in range(3):
#|                r=analyze(tris,rng.randrange(10**9))
#|                tested+=1;had_excess+=int(r['extra_even_dimensions']>0)
#|                had_protected+=int(any(k['protected_k'] for k in r['surfaces']))
#|    return dict(pairings=tested,with_missing_even_stars=had_excess,with_protected_surface=had_protected)
#|
#|
#|def stellar():
#|    ts=[(a,b,4+f) for f in range(4) for a,b in combinations([v for v in range(4) if v!=f],2)]
#|    rows=list(rows_of(ts).values());evens=[v for v in rows if v.bit_count()%2==0]
#|    d,w=shortest_bare(rows,evens,len(ts));assert d==4
#|    assert all((w & x).bit_count()%2==0 for x in rows)
#|    return {'t':12,'k':2,'bare_distance':d,'quad':[i for i in range(12) if w>>i&1],
#|            'face_triples':ts}
#|
#|
#|def replay_symmetric_example():
#|    tri=spanning_examples()['torus18']
#|    masks=list(rows_of(tri).values())
#|    d,w=shortest_bare(masks,masks,len(tri));assert d==4
#|    rows=[[i for i in range(18) if r>>i&1] for r in masks]
#|    # Search the whole cycle space for an opposite witness of the same weight;
#|    # a single odd intersection certifies nontriviality of both physical words.
#|    for support in combinations(range(18),4):
#|        z=sum(1<<j for j in support)
#|        if (w&z).bit_count()%2 and all((z&r).bit_count()%2==0 for r in masks):
#|            break
#|    else: raise AssertionError('Missing dual')
#|    doc={'n':18,'k':18-2*len(basis(masks)),'distance':4,'X_checks':rows,'Z_checks':rows,
#|         'X_logical':[i for i in range(18) if w>>i&1],'Z_logical':list(support)}
#|    return doc
#|
#|
#|def main():
#|    ap=argparse.ArgumentParser(description=__doc__)
#|    ap.add_argument('--full',action='store_true',help='compile and redo the independent exhaustive matching census')
#|    ap.add_argument('--emit',action='store_true',help='show the records; normal validation never overwrites evidence')
#|    options=ap.parse_args()
#|    flat={}
#|    for t,records in census().items():
#|        flat[str(t)]={typ:dict(sorted(Counter(r['distance'] for r in records if r['quotient'][3]==typ).items()))
#|                      for typ in ('torus','Klein')}
#|    findings=dict(component_examples=analyze_many(),random_pairings=random_paired(),stellar=stellar(),
#|                  geometric_flat_census=flat,sharp_example=replay_symmetric_example())
#|    findings=json.loads(json.dumps(findings))
#|    if options.emit:
#|        print(json.dumps(findings,indent=2));return
#|    assert findings==json.loads((ROOT/'triangular_records.json').read_text())
#|    if options.full:
#|        with tempfile.TemporaryDirectory() as t:
#|            compiler=shutil.which('c++') or shutil.which('g++') or shutil.which('clang++')
#|            if compiler is None:raise RuntimeError('A C++17 compiler is required for --full')
#|            exe=Path(t)/'flat_matchings'
#|            subprocess.run([compiler,'-O3','-std=c++17',str(ROOT/'flat_matchings.cpp'),'-o',str(exe)],check=True)
#|            answer=subprocess.check_output([str(exe)],text=True)
#|            assert answer.splitlines()==(ROOT/'matching_counts.txt').read_text().splitlines()
#|    print('Verified the triangle-splitting identities, both small-component bounds and the distance-four example.')
#|
#|
#|if __name__=='__main__':main()
#|
#|
# END MEMBER
