// Independent implementation. Build actual binary-word orbits, then transfer on their ideals.
// c++ -std=c++17 -O3 crosscheck.cpp -o crosscheck
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Count = unsigned __int128;
using Slice = std::uint32_t;
using State = std::array<unsigned char,6>;
using Shape = std::vector<unsigned>;

void add(Count &a, Count b) {
    if (~a < b) throw std::overflow_error("exact count");
    a+=b;
}

std::string decimal(Count n) {
    std::string out;
    do {out.push_back(char('0'+n%10)); n/=10;} while(n);
    return {out.rbegin(),out.rend()};
}

std::vector<Slice> orbitIdeals() {
    std::array<int,512> orb;
    orb.fill(-1);
    std::vector<int> words(512);
    std::iota(words.begin(),words.end(),0);
    std::stable_sort(words.begin(),words.end(),[](int a,int b){
        return __builtin_popcount(a)<__builtin_popcount(b);
    });
    int count=0;
    for(int w : words) {
        if(orb[w]>=0) continue;
        std::vector<int> queue{w};
        orb[w]=count;
        for(size_t i=0;i<queue.size();++i) {
            int u=queue[i];
            for(int g=0;g<4;++g) {
                int v=0;
                for(int j=0;j<9;++j) {
                    int target=(g==3)?(j+3)%9:(j/3==g?g*3+(j%3+1)%3:j);
                    v|=((u>>j)&1)<<target;
                }
                if(orb[v]<0) {orb[v]=count;queue.push_back(v);}
            }
        }
        ++count;
    }
    if(count!=24) throw std::runtime_error("unexpected number of word orbits");
    std::vector<Slice> covers(count);
    for(int w : words) for(int j=0;j<9;++j) if(w&(1<<j))
        covers[orb[w]] |= 1u<<orb[w^(1<<j)];
    std::vector<Slice> ideals{0};
    for(int x=0;x<count;++x) {
        auto previous=ideals.size();
        for(size_t i=0;i<previous;++i)
            if((ideals[i]&covers[x])==covers[x]) ideals.push_back(ideals[i]|(1u<<x));
    }
    if(ideals.size()!=132) throw std::runtime_error("unexpected number of orbit ideals");
    return ideals;
}

// Independently construct the order ideals of the unordered pair of five-chains.
// Their lifts are symmetric downsets in a 5-by-5 square. Enumerate all weakly
// decreasing row lengths and retain the self-transpose diagrams.
std::vector<Slice> triangleIdeals() {
    std::vector<Slice> ideals;
    for (int code=0; code<7776; ++code) {
        int quotient=code;
        int rows[5];
        for (int &r : rows) {r=quotient%6; quotient/=6;}
        if (!std::is_sorted(rows,rows+5,std::greater<int>())) continue;
        bool symmetric=true;
        Slice mask=0;
        unsigned index=0;
        for(int i=0;i<5;++i) for(int j=i;j<5;++j,++index) {
            if ((j<rows[i]) != (i<rows[j])) symmetric=false;
            if (j<rows[i]) mask|=1u<<index;
        }
        if (symmetric) ideals.push_back(mask);
    }
    std::sort(ideals.begin(),ideals.end());
    if (ideals.size()!=32) throw std::logic_error("symmetric diagrams");
    return ideals;
}

// Rows of the shape are in topological order. A row state records one of the 132
// ideals on each slice. Consequently an earlier slice contains every later
// slice above it. Unused entries in the fixed-size state are ignored.
class Transfer {
    std::vector<Slice> ideals;
    unsigned q, axes;
    Shape earlier;
    std::vector<State> states;
    std::vector<unsigned> offsets;
    std::vector<std::vector<int>> rank;
    std::vector<std::vector<unsigned>> interval;
    std::vector<unsigned> idealIndex;

    unsigned upperBound(const State &s,unsigned axis) const {
        Slice upper=ideals.back();
        for(unsigned j=0;j<axis;++j) if(earlier[axis]&(1u<<j)) upper &= ideals[s[j]];
        return idealIndex[upper];
    }
    unsigned prefix(const State &s) const {
        unsigned value=0;
        for(unsigned j=0;j+1<axes;++j) value=value*q+s[j];
        return value;
    }
    unsigned position(const State &s) const {
        int last=rank[upperBound(s,axes-1)][s[axes-1]];
        if(last<0) throw std::logic_error("invalid tuple");
        return offsets[prefix(s)]+static_cast<unsigned>(last);
    }
    void enumerate(State &s,unsigned axis) {
        if(axis+1==axes) offsets[prefix(s)]=static_cast<unsigned>(states.size());
        unsigned ceiling=upperBound(s,axis);
        for(unsigned i : interval[ceiling]) {
            s[axis]=static_cast<unsigned char>(i);
            if(axis+1==axes) states.push_back(s);
            else enumerate(s,axis+1);
        }
    }
public:
    Transfer(std::vector<Slice> base, Shape shape) : ideals(std::move(base)),
            q(static_cast<unsigned>(ideals.size())), axes(static_cast<unsigned>(shape.size())),
            earlier(std::move(shape)) {
        if(axes==0 || axes>6 || q>256) throw std::logic_error("state dimensions");
        size_t prefixes=1;
        for(unsigned j=1;j<axes;++j) prefixes*=q;
        offsets.resize(prefixes);
        idealIndex.resize(ideals.back()+1);
        for(unsigned i=0;i<q;++i) idealIndex[ideals[i]]=i;
        rank.assign(q,std::vector<int>(q,-1));
        interval.resize(q*q);
        for(unsigned upper=0;upper<q;++upper) for(unsigned lower=0;lower<q;++lower) {
            if((ideals[upper]&ideals[lower])!=ideals[lower]) continue;
            auto &list=interval[lower*q+upper];
            for(unsigned i=0;i<q;++i)
                if((ideals[i]&ideals[lower])==ideals[lower] && (ideals[i]&ideals[upper])==ideals[i]) {
                    if(lower==0) rank[upper][i]=static_cast<int>(list.size());
                    list.push_back(i);
                }
        }
        State blank{};
        enumerate(blank,0);
    }

    Count run(unsigned levels) const {
        std::vector<Count> ways(states.size(),1);
        for(unsigned level=1;level<levels;++level) for(unsigned axis=0;axis<axes;++axis) {
            for(size_t k=states.size();k-->0;) {
                State s=states[k];
                Slice lower=0;
                for(unsigned j=axis+1;j<axes;++j) if(earlier[j]&(1u<<axis)) lower|=ideals[s[j]];
                const auto &choices=interval[idealIndex[lower]*q+s[axis]];
                Count value=0;
                for(unsigned i : choices) {
                    s[axis]=static_cast<unsigned char>(i);
                    add(value,ways[position(s)]);
                }
                ways[k]=value;
            }
        }
        Count total=0;
        for(Count v : ways) add(total,v);
        return total;
    }
};

int main(int argc,char **argv) {
    // Use the four-chain on the extra three cyclic coordinates throughout.
    // The other factor for 14 is a diamond; interchange the two factors for
    // this row to compute with a four-step transfer through diamond slices.
    for(int n=12;n<=15;++n) {
        if(argc==2 && std::stoi(argv[1])!=n) continue;
        bool diamond=(n==14);
        Transfer t(orbitIdeals(),diamond?Shape{0,1,1,7}:Shape{0,1,3,7});
        unsigned length=(n==12)?1:(n==13)?2:4;
        auto count=t.run(length);
        std::cout<<n<<" "<<decimal(count)<<" mod 3 = "<<decimal(count%3)<<std::endl;
    }
    for(int n=13;n<=15;++n) {
        if(argc==2 && std::stoi(argv[1])!=n) continue;
        // Factors C2, C3 or C3 x C2 after splitting off C5.
        Shape shape=(n==13)?Shape{0,1}:(n==14)?Shape{0,1,3}:Shape{0,1,1,7,5,31};
        Transfer t(triangleIdeals(),shape);
        auto count=t.run(5);
        std::cout<<n<<" "<<decimal(count)<<" mod 2 = "<<decimal(count%2)<<std::endl;
    }
}
