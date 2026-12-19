// c++ -std=c++17 -O3 congruences.cpp -o congruences
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned __int128;
using Id = std::uint32_t;
using Poset = std::vector<Mask>; // All strict predecessors, in a linear extension.

Mask bit(unsigned i) { return Mask{1} << i; }

void add(Mask &a, Mask b) {
    if (~a < b) throw std::overflow_error("count exceeds 128 bits");
    a += b;
}

std::string decimal(Mask value) {
    std::string s;
    do {
        s.push_back(static_cast<char>('0' + value % 10));
        value /= 10;
    } while (value);
    return std::string(s.rbegin(), s.rend());
}

Poset necklaceBox() {
    using Triple = std::array<int, 3>;
    auto rotate = [](Triple t) -> Triple { return {t[1], t[2], t[0]}; };
    std::vector<Triple> reps;
    for (int x = 0; x < 4; ++x) for (int y = 0; y < 4; ++y) for (int z = 0; z < 4; ++z) {
        Triple t{x,y,z};
        if (t <= rotate(t) && t <= rotate(rotate(t))) reps.push_back(t);
    }
    std::sort(reps.begin(), reps.end(), [](Triple a, Triple b) {
        return a[0]+a[1]+a[2] < b[0]+b[1]+b[2];
    });
    Poset lower(reps.size());
    for (unsigned i = 0; i < reps.size(); ++i) {
        for (unsigned j = 0; j < i; ++j) {
            Triple a = reps[j];
            for (int r = 0; r < 3; ++r, a = rotate(a)) {
                if (a[0] <= reps[i][0] && a[1] <= reps[i][1] && a[2] <= reps[i][2]) {
                    lower[i] |= bit(j);
                }
            }
        }
    }
    return lower;
}

Poset product(const Poset &a, const Poset &b) {
    if (a.size() * b.size() > 128) throw std::runtime_error("base poset too large");
    Poset lower(a.size() * b.size());
    for (unsigned i=0; i<a.size(); ++i) for (unsigned j=0; j<b.size(); ++j) {
        for (unsigned k=0; k<=i; ++k) for (unsigned l=0; l<=j; ++l) {
            if ((i!=k || j!=l) && (i==k || (a[i]&bit(k))) && (j==l || (b[j]&bit(l))))
                lower[i*b.size()+j] |= bit(k*b.size()+l);
        }
    }
    return lower;
}

// Open addressing stores only an index per slot. Full mask equality resolves collisions.
struct Index {
    const std::vector<Mask> &keys;
    std::vector<Id> slots;
    static constexpr Id empty = std::numeric_limits<Id>::max();

    static std::uint64_t mix(std::uint64_t x) {
        x ^= x >> 30; x *= UINT64_C(0xbf58476d1ce4e5b9);
        x ^= x >> 27; x *= UINT64_C(0x94d049bb133111eb);
        return x ^ (x >> 31);
    }
    std::size_t slot(Mask m) const {
        return mix(static_cast<std::uint64_t>(m) ^ mix(static_cast<std::uint64_t>(m >> 64))) & (slots.size()-1);
    }
    explicit Index(const std::vector<Mask>& masks) : keys(masks) {
        if (keys.size() >= empty) throw std::overflow_error("state index");
        std::size_t size=2;
        while (size < keys.size()*2) size*=2;
        slots.assign(size, empty);
        for (Id i=0; i<keys.size(); ++i) {
            auto p=slot(keys[i]);
            while (slots[p]!=empty) p=(p+1)&(size-1);
            slots[p]=i;
        }
    }
    Id get(Mask m) const {
        auto p=slot(m);
        while (slots[p]!=empty && keys[slots[p]]!=m) p=(p+1)&(slots.size()-1);
        if (slots[p]==empty) throw std::runtime_error("missing ideal");
        return slots[p];
    }
};

std::vector<Mask> countChains(const Poset &lower, unsigned length) {
    std::vector<Mask> upper(lower.size());
    std::vector<Mask> ideals{0};
    for (unsigned x=0; x<lower.size(); ++x) {
        for (unsigned y=0; y<x; ++y) if (lower[x]&bit(y)) upper[y]|=bit(x);
        const auto size=ideals.size();
        for (std::size_t i=0; i<size; ++i)
            if ((ideals[i]&lower[x])==lower[x]) ideals.push_back(ideals[i]|bit(x));
    }
    Index index(ideals);
    std::vector<Mask> ways(ideals.size(), 1);
    std::vector<Mask> totals(length);
    totals[0]=ideals.size();
    for (unsigned step=1; step<totals.size(); ++step) {
        for (unsigned x=0; x<lower.size(); ++x) {
            Mask forbidden = upper[x] | bit(x);
            for (Id i=0; i<ideals.size(); ++i) {
                if ((ideals[i]&forbidden)==bit(x))
                    add(ways[i], ways[index.get(ideals[i]^bit(x))]);
            }
        }
        for (auto v : ways) add(totals[step], v);
    }
    return totals;
}

// After quotienting a product of two five-chains by interchange, its
// ordered representatives are weakly increasing pairs.
Poset triangleFive() {
    std::vector<std::pair<int,int>> pairs;
    Poset lower;
    for (int i=0; i<5; ++i) for (int j=i; j<5; ++j) {
        Mask predecessors=0;
        for (unsigned k=0; k<pairs.size(); ++k)
            if (pairs[k].first<=i && pairs[k].second<=j) predecessors|=bit(k);
        pairs.emplace_back(i,j);
        lower.push_back(predecessors);
    }
    return lower;
}

// The two triangle factors need either a straight or a crossed matching.
// The lexicographic ordering of the two indices is a linear extension.
Poset unorderedTrianglePairs(const Poset &t) {
    auto le = [&](unsigned i, unsigned j) { return i == j || (t[j] & bit(i)); };
    std::vector<std::pair<unsigned, unsigned>> points;
    Poset lower;
    for (unsigned i=0; i<t.size(); ++i) for (unsigned j=i; j<t.size(); ++j) {
        Mask predecessors=0;
        for (unsigned k=0; k<points.size(); ++k) {
            auto [a,b]=points[k];
            if ((le(a,i) && le(b,j)) || (le(a,j) && le(b,i))) predecessors |= bit(k);
        }
        points.emplace_back(i,j);
        lower.push_back(predecessors);
    }
    return lower;
}

int main(int argc, char **argv) {
    try {
        const Poset x=necklaceBox();
        const Poset one{0}, two{0,1}, square{0,1,1,7}, four{0,1,3,7};
        const std::map<int,Poset> factors{{12,one},{13,two},{14,square},{15,four}};
        for (const auto &entry : factors) {
            if (argc==2 && std::stoi(argv[1])!=entry.first) continue;
            auto base=product(x,entry.second);
            auto counts=countChains(base,4);
            std::cout << entry.first << " " << base.size();
            for (auto v : counts) std::cout << " " << decimal(v);
            std::cout << " mod 3 = " << decimal(counts.back()%3) << std::endl;
        }
        const Poset tri=triangleFive(), three{0,1,3};
        for (int n=13; n<=15; ++n) {
            if (argc==2 && std::stoi(argv[1])!=n) continue;
            auto tail=(n==13)?two:(n==14)?three:product(three,two);
            auto base=product(tri,tail);
            auto counts=countChains(base,5);
            std::cout << n << " " << base.size();
            for (auto v : counts) std::cout << " " << decimal(v);
            std::cout << " mod 2 = " << decimal(counts.back()%2) << std::endl;
        }
        if (argc==1 || std::stoi(argv[1])==17) {
            auto base=unorderedTrianglePairs(tri);
            auto counts=countChains(base,2);
            std::cout << "17 " << base.size() << " " << decimal(counts[0])
                      << " " << decimal(counts[1]) << " mod 2 = "
                      << decimal(counts[1]%2) << std::endl;
        }
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
