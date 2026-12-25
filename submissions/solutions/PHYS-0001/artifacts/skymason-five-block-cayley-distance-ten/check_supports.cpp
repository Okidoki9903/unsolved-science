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
    std::vector<Row> added;
    bool compute_span = false;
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
        if (!reduce(word,compute_span)) return false;
        if (compute_span) {
            added.push_back(chosen);
            std::sort(added.back().begin(),added.back().end());
            return false;
        }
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

int main(int argc,char** argv) {
    int n,nc,ns,cap;
    if (!(std::cin>>n>>nc>>ns>>cap)) return 1;
    Search search(n,nc,cap);
    search.compute_span = argc>1;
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
    for (const Row& row:search.added){
        for(int q:row) std::cout<<q<<" ";
        std::cout<<"\n";
    }
}
