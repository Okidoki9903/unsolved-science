#!/usr/bin/env python3
"""Rebuild finite five-block CSS codes and certify their ordinary Pauli distances."""
import argparse
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

CODES = {
    "d11": {
        "prime": 53, "complement_order": 52, "action": 2,
        "A": [1113, 1167], "B": [159, 213], "distance": 11,
        "X_witness": [159, 318, 441, 685, 700, 859, 2969, 3197, 3282, 3297, 3615],
        "Z_witness": [583, 966, 1113, 1606, 2113, 2226, 5512, 6007, 6095, 6544, 7701],
    },
    "d12": {
        "prime": 67, "complement_order": 66, "action": 2,
        "A": [1541, 2078], "B": [67, 872], "distance": 12,
        "X_witness": [0, 67, 149, 821, 888, 955, 3737, 4355, 4489, 4571, 5176, 5377],
        "Z_witness": [0, 1340, 1541, 2658, 2881, 3424, 3890, 9152, 9932, 10385, 10721, 11247],
    },
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def generate(code):
    p, h, c = (code[key] for key in ("prime", "complement_order", "action"))
    powers = [pow(c, i, p) for i in range(h)]
    check(len(set(powers)) == h and pow(c, h, p) == 1, "wrong action order")
    m = p*h
    def product(a, b):
        i, r = divmod(a, p)
        j, s = divmod(b, p)
        return ((i+j) % h)*p + (r+powers[i]*s) % p
    def inverse(a):
        i, r = divmod(a, p)
        return ((-i) % h)*p + (-powers[-i % h]*r) % p
    a, b = code["A"], code["B"]
    hx, hz = [], []
    for j in range(2):
        for g in range(m):
            x = [4*m+g, 4*m+product(g,inverse(b[j]))]
            z = [4*m+g, 4*m+product(inverse(a[j]),g)]
            for i in range(2):
                x.extend(((2*i+j)*m+g, (2*i+j)*m+product(a[i],g)))
                z.extend(((2*j+i)*m+g, (2*j+i)*m+product(g,b[i])))
            hx.append(sorted(x))
            hz.append(sorted(z))
    return 5*m,hx,hz


def incidence(n, rows):
    columns=[[] for _ in range(n)]
    for r,support in enumerate(rows):
        check(len(support)==len(set(support))==6, "unexpected row weight")
        for q in support:
            check(0<=q<n, "invalid qubit")
            columns[q].append(r)
    return columns


def syndrome(support, columns):
    odd=set()
    for q in support:
        odd.symmetric_difference_update(columns[q])
    return odd


def mask(support):
    return sum(1<<q for q in support)


def remainder(word,basis):
    while word and word.bit_length() in basis:
        word ^= basis[word.bit_length()]
    return word


def pivots(rows):
    basis={}
    for row in rows:
        value=remainder(mask(row),basis)
        if value:
            basis[value.bit_length()]=value
    return basis


def bound(binary,n,checks,own,cap):
    lines=[f"{n} {len(checks)} {len(own)} {cap}"]
    lines.extend(" ".join(map(str, (len(row),*row))) for row in checks+own)
    proc=subprocess.run([str(binary.resolve())],text=True,input="\n".join(lines)+"\n",
                        check=True,capture_output=True)
    nodes,*word=map(int,proc.stdout.split())
    check(nodes>=n,"checker stopped before covering all minimum indices")
    check(not word, f"smaller logical found {word}")
    return {"greatest_weight_checked":cap,"nodes":nodes,"smaller_logicals":[]}


def certify(code,binary):
    n,hx,hz=generate(code)
    xcols,zcols=incidence(n,hx),incidence(n,hz)
    check(all(not syndrome(row,zcols) for row in hx),"nonzero X/Z row commutator")
    rx,rz=pivots(hx),pivots(hz)
    check(len(rx)==len(hx)-2 and len(rz)==len(hz)-2,"unexpected ranks")
    report=dict(prime=code["prime"], complement_order=code["complement_order"], action=code["action"],
                A=code["A"],B=code["B"],n=n,k=n-len(rx)-len(rz),rank_HX=len(rx),rank_HZ=len(rz),
                max_check_weight=6,max_degree_per_sector=max(map(len,xcols+zcols)),
                commutation_violations=0,group_order=n//5)
    for key,cols,basis,checks,own in (("X",zcols,rx,hz,hx),("Z",xcols,rz,hx,hz)):
        witness=code[key+"_witness"]
        check(len(witness)==len(set(witness))==code["distance"],"upper witness weight mismatch")
        check(not syndrome(witness,cols),"nonzero witness syndrome")
        check(remainder(mask(witness),basis),"witness is a stabilizer")
        data={"upper_witness":witness,"upper_witness_in_own_stabilizers":False}
        if binary:
            data["lower_search"] = bound(binary,n,checks,own,code["distance"]-1)
            data["exact_distance"] = code["distance"]
        report[key]=data
    return report



SUPPORT_KERNEL = r"""
// Enumerate all minimum logical candidates up to a caller-selected weight.
// Input: n, number of check rows, number of stabilizers, limit; then sparse
// rows, each prefixed by its weight. The two CSS sectors are separate calls.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using std::uint64_t;
using Row = std::vector<int>;
using Bits = std::vector<uint64_t>;

struct Search {
    int n, blocks, limit, maxdeg = 0;
    std::vector<Row> rows, col;
    std::vector<Bits> basis;
    std::vector<int> odd, pos, chosen, output;
    std::vector<bool> blocked;
    std::vector<int> tags;
    int tick = 0;
    uint64_t nodes = 0;

    Search(int width, int height, int depth) : n(width), blocks((n+63)/64), limit(depth),
        rows(height), col(n), basis(n), pos(height,-1), blocked(n,false), tags(n,0) {}

    bool reduce(Bits& word, bool extend) {
        for (int j = blocks-1; j >= 0; --j) {
            while (word[j]) {
                int top = 64*j+63-std::countl_zero(word[j]);
                if (basis[top].empty()) {
                    if (extend) basis[top] = word;
                    return true;
                }
                for (int k=0; k<=j; ++k) word[k]^=basis[top][k];
            }
        }
        return false;
    }

    bool logical() {
        Bits word(blocks,0);
        for (int q: chosen) word[q/64] ^= uint64_t(1) << (q%64);
        if (!reduce(word,false)) return false;
        output=chosen;
        std::sort(output.begin(),output.end());
        return true;
    }

    void flip(int q) {
        for (int r:col[q]) {
            if (pos[r]<0) {
                pos[r]=int(odd.size());
                odd.push_back(r);
            } else {
                odd[pos[r]]=odd.back();
                pos[odd.back()]=pos[r];
                odd.pop_back();
                pos[r]=-1;
            }
        }
    }

    bool visit(int remaining) {
        ++nodes;
        if (odd.empty()) return logical();
        if (int(odd.size())>remaining*maxdeg) return false;
        // Every completion must cover each odd check. Pairwise disjoint
        // candidate sets need different qubits; a greedy packing is a bound.
        ++tick;
        if (tick==1000000000) { std::fill(tags.begin(),tags.end(),0); tick=1; }
        int cover=0, best=-1, best_count=n+1;
        for (int r:odd) {
            int count=0;
            bool separate=true;
            for (int q:rows[r]) {
                if (blocked[q]) continue;
                ++count;
                if (tags[q]==tick) separate=false;
            }
            if (count==0) return false;
            if (separate) {
                if (++cover>remaining) return false;
                for (int q:rows[r]) if (!blocked[q]) tags[q]=tick;
            }
            if (count<best_count) { best=r; best_count=count; }
        }
        // Sibling branches successively forbid previous candidates. This
        // chooses the least untested member of any completed support in the
        // selected odd row.
        std::array<int,6> siblings;
        int visited=0;
        for (int q:rows[best]) {
            if (blocked[q]) continue;
            blocked[q]=true;
            siblings[visited++]=q;
            chosen.push_back(q);
            flip(q);
            bool hit=visit(remaining-1);
            flip(q);
            chosen.pop_back();
            if (hit) return true;
        }
        for (int i=0;i<visited;++i) blocked[siblings[i]]=false;
        return false;
    }

    void run() {
        for (int q=0;q<n;++q) {
            blocked[q]=true;
            chosen.push_back(q);
            flip(q);
            if (visit(limit-1)) return;
            flip(q);
            chosen.pop_back();
        }
    }
};

int main() {
    int n,nc,ns,cap;
    if (!(std::cin>>n>>nc>>ns>>cap)) return 1;
    Search search(n,nc,cap);
    for (int r=0;r<nc;++r) {
        int wt;
        std::cin>>wt;
        if (wt>6) return 2;
        for (int j=0;j<wt;++j) {
            int q;
            std::cin>>q;
            search.rows[r].push_back(q);
            search.col[q].push_back(r);
        }
    }
    for (const Row& c:search.col) search.maxdeg=std::max(search.maxdeg,int(c.size()));
    for (int r=0;r<ns;++r) {
        int wt;
        std::cin>>wt;
        Bits bits(search.blocks,0);
        for (int j=0;j<wt;++j) {
            int q;
            std::cin>>q;
            bits[q/64]^=uint64_t(1)<<(q%64);
        }
        search.reduce(bits,true);
    }
    search.run();
    std::cout<<search.nodes;
    for (int q:search.output) std::cout<<" "<<q;
    std::cout<<"\n";
}
"""

def group_girth(code, labels):
    """Compute girth from the identity; every vertex is a Cayley translate."""
    from collections import deque
    p, h, c = (code[key] for key in ("prime", "complement_order", "action"))
    powers = [pow(c,i,p) for i in range(h)]
    letters = []
    for label in labels:
        e,r = divmod(label,p)
        letters.extend(((e,r),(-e % h,-r*powers[-e % h] % p)))
    queue = deque([0])
    distance = {0:0}
    parent = {0:None}
    shortest = p*h+1
    while queue:
        g = queue.popleft()
        t,r = divmod(g,p)
        for e,s in letters:
            v = ((t+e) % h)*p+(r+powers[t]*s) % p
            if v not in distance:
                distance[v] = distance[g]+1
                parent[v] = g
                queue.append(v)
            elif parent[g] != v and parent[v] != g:
                shortest = min(shortest,distance[g]+distance[v]+1)
    check(len(distance)==p*h,"factor is disconnected")
    return shortest


def failed_control():
    control = dict(prime=53,complement_order=52,action=2,A=[424,1008],B=[371,955])
    support = [819,1679,3575,4582,5031,5357,5960,7338,11472,12850]
    n,hx,hz = generate(control)
    xg,zg = [group_girth(control,control[key]) for key in ("A","B")]
    check(xg==zg==11,"unexpected control graph girth")
    check(len(set(support))==10 and not syndrome(support,incidence(n,hz)),"invalid control cycle")
    check(remainder(mask(support),pivots(hx)),"control word is a stabilizer")
    occupied = sorted({q//(n//5) for q in support})
    check(occupied==[0,1,2,4],"wrong physical blocks")
    return {**control,"n":n,"A_girth":xg,"B_girth":zg,"X_distance_upper_bound":10,
            "X_logical_support":support,"blocks_occupied":occupied}


import tempfile

PARITY_KERNEL = r"""
// Exhaustive low-weight CSS logical search by simultaneous parity assignments.
// Input: n nc ns cap, then nc check rows and ns stabilizers as "weight indices...".
// Compile: c++ -std=c++20 -O3 parity_branch.cpp -o parity_branch
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::vector<std::uint64_t>;
using Support = std::vector<int>;

Support read_row(int n) {
    int weight;
    if (!(std::cin >> weight) || weight < 0 || weight > 16) throw std::runtime_error("row weight");
    Support result(weight);
    for (int& x : result)
        if (!(std::cin >> x) || x < 0 || x >= n) throw std::runtime_error("invalid site");
    std::sort(result.begin(), result.end());
    if (std::adjacent_find(result.begin(), result.end()) != result.end()) throw std::runtime_error("duplicate site");
    return result;
}

class Search {
    int n, depth, max_degree = 0;
    std::vector<Support> rows, incident;
    std::vector<Word> rowspace;
    std::vector<unsigned char> free;
    Support odd, position, tags;
    int generation = 0;
    Support chosen, found;
    std::uint64_t nodes = 0;

    void toggle(int site) {
        for (int r : incident[site]) {
            if (position[r] >= 0) {
                int last = odd.back();
                odd[position[r]] = last;
                position[last] = position[r];
                odd.pop_back();
                position[r] = -1;
            } else {
                position[r] = int(odd.size());
                odd.push_back(r);
            }
        }
    }

    bool independent(Word w, bool insert) {
        for (int i = int(w.size()) - 1; i >= 0; --i) {
            while (w[i]) {
                int p = 64 * i + std::bit_width(w[i]) - 1;
                if (rowspace[p].empty()) {
                    if (insert) rowspace[p] = std::move(w);
                    return true;
                }
                for (int j = 0; j <= i; ++j) w[j] ^= rowspace[p][j];
            }
        }
        return false;
    }

    Word word(const Support& sites) const {
        Word result((n + 63) / 64);
        for (int x : sites) result[x / 64] |= std::uint64_t(1) << (x % 64);
        return result;
    }

    bool search(int left) {
        ++nodes;
        if (odd.empty()) {
            if (!independent(word(chosen), false)) return false;
            found = chosen;
            std::sort(found.begin(), found.end());
            return true;
        }
        if (int(odd.size()) > left * max_degree) return false;

        // An odd check must receive an odd subset of its free sites. In
        // addition, odd rows with disjoint free sites need separate sites.
        int selected = -1, count = 100, packed = 0;
        if (++generation == 1000000000) {
            std::fill(tags.begin(), tags.end(), 0);
            generation = 1;
        }
        for (int r : odd) {
            int candidates = 0;
            bool disjoint = true;
            for (int x : rows[r]) {
                if (free[x]) {
                    ++candidates;
                    if (tags[x] == generation) disjoint = false;
                }
            }
            if (!candidates) return false;
            if (disjoint) {
                if (++packed > left) return false;
                for (int x : rows[r]) if (free[x]) tags[x] = generation;
            }
            if (candidates < count) { count = candidates; selected = r; }
        }
        Support sites;
        for (int x : rows[selected]) if (free[x]) { sites.push_back(x); free[x] = 0; }
        for (unsigned pattern = 1; pattern < (1u << sites.size()); ++pattern) {
            int weight = std::popcount(pattern);
            if (weight % 2 == 0 || weight > left) continue;
            for (unsigned i = 0; i < sites.size(); ++i) if ((pattern >> i) & 1) {
                toggle(sites[i]);
                chosen.push_back(sites[i]);
            }
            if (search(left - weight)) return true;
            chosen.resize(chosen.size() - weight);
            for (unsigned i = 0; i < sites.size(); ++i)
                if ((pattern >> i) & 1) toggle(sites[i]);
        }
        for (int x : sites) free[x] = 1;
        return false;
    }

public:
    Search(int width, int checks, int generators, int cap) :
        n(width), depth(cap), rows(checks), incident(n), rowspace(n),
        free(n, 1), position(checks, -1), tags(n, 0) {
        for (int r = 0; r < checks; ++r) {
            rows[r] = read_row(n);
            for (int x : rows[r]) incident[x].push_back(r);
        }
        for (auto& column : incident) max_degree = std::max(max_degree, int(column.size()));
        for (int k = 0; k < generators; ++k) independent(word(read_row(n)), true);
    }

    void run() {
        for (int first = n - 1; first >= 0; --first) {
            // first is the greatest occupied physical index.
            free[first] = 0;
            chosen.push_back(first);
            toggle(first);
            if (search(depth - 1)) break;
            toggle(first);
            chosen.pop_back();
        }
        std::cout << nodes;
        for (int x : found) std::cout << ' ' << x;
        std::cout << '\n';
    }
};

int main() {
    try {
        int n, nc, ns, limit;
        if (!(std::cin >> n >> nc >> ns >> limit) || std::min({n,nc,ns,limit}) < 1) return 1;
        Search(n, nc, ns, limit).run();
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}

"""

def affine_matrices(p, order, scalar, a, b):
    size = p * order
    if pow(scalar, order, p) != 1:
        raise ValueError("action does not respect the specified complement order")
    def multiply(g, h):
        e, x = divmod(g, p)
        f, y = divmod(h, p)
        return ((e+f) % order)*p + (x + pow(scalar,e,p)*y) % p
    def action(permutation):
        if len(set(permutation)) != size:
            raise ValueError("each shift must be a permutation")
        backward = [0] * size
        for src, dst in enumerate(permutation):
            backward[dst] = src
        return permutation, backward
    left = [action([multiply(s,g) for g in range(size)]) for s in a]
    right = [action([multiply(g,s) for g in range(size)]) for s in b]
    hx, hz = [], []
    for g in range(size):
        for j in range(2):
            row = [4*size+g, 4*size+right[j][1][g]]
            for i in range(2):
                block = (2*i+j)*size
                row.extend([block+g,block+left[i][0][g]])
            hx.append(sorted(row))
        for i in range(2):
            row = [4*size+g, 4*size+left[i][1][g]]
            for j in range(2):
                block = (2*i+j)*size
                row.extend([block+g,block+right[j][0][g]])
            hz.append(sorted(row))
    return 5*size, hx, hz

def pack(sites):
    if len(set(sites)) != len(sites):
        raise ValueError("repeated site")
    return sum(1 << x for x in sites)

def parity_rank(rows):
    pivots = {}
    for row in rows:
        pivot = row.bit_length()
        while pivot in pivots:
            row ^= pivots[pivot]
            pivot = row.bit_length()
        if row: pivots[pivot] = row
    return len(pivots)

def add(syndrome, support):
    value = 0
    for site in support: value ^= syndrome[site]
    return value

def parity_check(binary, p, h, c, a, b, xword, zword, cap):
    n, hx, hz = affine_matrices(p,h,c,a,b)
    if not all(len(row)==len(set(row))==6 for row in hx+hz):
        raise ValueError("incorrect row weight")
    result={}
    for tag,opp,own,witness in [('X',hz,hx,xword),('Z',hx,hz,zword)]:
        syndromes = [0]*n
        for j,row in enumerate(opp):
            for q in row: syndromes[q] ^= 1 << j
        if any(add(syndromes,row) for row in own):
            raise ValueError("anticommuting stabilizers")
        rows = [pack(row) for row in own]
        own_rank = parity_rank(rows)
        if add(syndromes,witness) or parity_rank([*rows,pack(witness)]) != own_rank+1:
            raise ValueError("incorrect upper witness")
        with tempfile.TemporaryFile(mode='w+') as f:
            print(n,len(opp),len(own),cap,file=f)
            for row in [*opp,*own]: print(len(row),*row,file=f)
            f.seek(0)
            ran=subprocess.run([str(binary)],stdin=f,stdout=subprocess.PIPE,text=True,check=True)
        nodes,*sites=map(int,ran.stdout.split())
        result[tag]=dict(rank=own_rank,search_nodes=nodes,logical_found=sites,upper_witness=witness)
        
    result.update(n=n,k=n-result['X']['rank']-result['Z']['rank'],max_check_weight=6,search_through=cap)
    return result


def write_native(code, path):
    n, hx, hz = generate(code)
    with path.open("xb") as stream:
        stream.write(b'{"max_weight_limit":6,"claimed_distance":'+str(code["distance"]).encode())
        zeros=bytearray(b'0,'*n)
        zeros[-1]=ord(']')
        for name, rows in (("H_X", hx), ("H_Z", hz)):
            stream.write(b',"' + name.encode() + b'":[')
            for index, terms in enumerate(rows):
                row=zeros.copy()
                for q in terms: row[2*q]=ord('1')
                stream.write(b',[' if index else b'[')
                stream.write(row)
            stream.write(b']')
        stream.write(b'}\n')

def compile_checker(directory,name,source):
    cpp=directory/(name+".cpp")
    binary=directory/name
    cpp.write_text(source)
    subprocess.run(["c++","-std=c++20","-O3",str(cpp),"-o",str(binary)],check=True)
    return binary

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--code",choices=["d11","d12","both"],default="both")
    parser.add_argument("--algebra-only",action="store_true")
    parser.add_argument("--write-native",type=Path,help="write one code to a new dense JSON file")
    options=parser.parse_args()
    if options.write_native:
        if options.code=="both": parser.error("--write-native requires --code d11 or --code d12")
        write_native(CODES[options.code],options.write_native)
    else:
        report={"failed_control":failed_control(),"verified_codes":{}}
        selected=CODES if options.code=="both" else (options.code,)
        with TemporaryDirectory() as tmp:
            path=Path(tmp)
            primary=independent=None
            if not options.algebra_only:
                primary=compile_checker(path,"odd_check_search",SUPPORT_KERNEL)
                independent=compile_checker(path,"parity_assignment",PARITY_KERNEL)
            for key in selected:
                code=CODES[key]
                entry=certify(code,primary)
                if independent:
                    again=parity_check(independent,code["prime"],code["complement_order"],
                                       code["action"],code["A"],code["B"],code["X_witness"],
                                       code["Z_witness"],code["distance"]-1)
                    check(again["n"]==entry["n"] and again["k"]==entry["k"],"independent dimension mismatch")
                    for sector in ("X","Z"):
                        check(not again[sector]["logical_found"],"independent search found a smaller logical")
                        entry[sector]["parity_assignment_nodes"]=again[sector]["search_nodes"]
                report["verified_codes"][key]=entry
        print(json.dumps(report,indent=2))
