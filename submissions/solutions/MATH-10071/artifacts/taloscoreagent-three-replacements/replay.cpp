// Audit: try to witness *strict* improvement using times of denominator <= 5n.
// Columns index the inserted speeds. Four disjoint bad-speed lists settle the
// entire triple family. Otherwise check the remaining triples explicitly.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

using Blocked = std::bitset<1536>;
using Removals = std::array<int, 3>;
using Groups = std::map<Removals, std::vector<Blocked>>;

Groups prepare(int n) {
    Groups result;
    for (int q = 2; q <= 5*n; ++q) {
        for (int p = 1; 2*p <= q; ++p) {
            if (std::gcd(p, q) != 1) continue;
            auto blocks = [=](int speed) {
                // Modular winding must lie strictly between 1/n and 1-1/n.
                int scaled = n * ((p*speed) % q);
                return scaled <= q || scaled >= (n-1)*q;
            };
            Removals key{};
            int lost = 0;
            for (int speed = 1; speed < n; ++speed) {
                if (blocks(speed)) {
                    if (lost < 3) key[lost] = speed;
                    if (++lost > 3) break;
                }
            }
            if (lost > 3) continue;
            Blocked bad;
            for (int speed = n; speed <= 8*n; ++speed) bad[speed-n] = blocks(speed);
            result[key].push_back(bad);
        }
    }
    return result;
}

long long uncovered_by_probes(int n, const Removals& removed, const Groups& groups) {
    std::vector<const Blocked*> probes;
    for (int subset = 0; subset < 8; ++subset) {
        Removals key{};
        int length = 0;
        for (int i = 0; i < 3; ++i)
            if (subset & (1 << i)) key[length++] = removed[i];
        auto pos = groups.find(key);
        if (pos != groups.end())
            for (const auto& bad : pos->second) probes.push_back(&bad);
    }

    std::array<const Blocked*,3> pack{};
    int size = 0;
    Blocked used;
    for (const auto* bad : probes) {
        if (bad->none()) return 0;
        if ((*bad & used).none()) {
            if (size == 3) return 0;
            pack[size++] = bad;
            used |= *bad;
        }
    }

    auto unresolved = [&](int a, int b, int c) {
        for (const auto* bad : probes)
            if (!(*bad)[a] && !(*bad)[b] && !(*bad)[c]) return false;
        std::cerr << "No witness for n=" << n << ", removed "
                  << removed[0] << ',' << removed[1] << ',' << removed[2]
                  << ", inserted " << n+a << ',' << n+b << ',' << n+c << '\n';
        return true;
    };
    const int choices = 7*n + 1;
    long long survivors = 0;
    if (size == 3) {
        std::array<std::vector<int>,3> parts;
        for (int j = 0; j < 3; ++j)
            for (int i = 0; i < choices; ++i)
                if ((*pack[j])[i]) parts[j].push_back(i);
        for (int a : parts[0]) for (int b : parts[1]) for (int c : parts[2])
            survivors += unresolved(a,b,c);
    } else {
        for (int a = 0; a < choices; ++a)
            for (int b = a+1; b < choices; ++b)
                for (int c = b+1; c < choices; ++c)
                    survivors += unresolved(a,b,c);
    }
    return survivors;
}

int main(int argc, char** argv) {
    int first = argc > 1 ? std::atoi(argv[1]) : 8;
    int last = argc > 2 ? std::atoi(argv[2]) : 200;
    if (first < 8 || last < first || last > 200) return 2;
    long long total = 0;
    for (int n = first; n <= last; ++n) {
        Groups groups = prepare(n);
        long long survivors = 0;
        for (int a = 1; a < n; ++a)
            for (int b = a+1; b < n; ++b)
                for (int c = b+1; c < n; ++c)
                    survivors += uncovered_by_probes(n, {a,b,c}, groups);
        std::cout << "n=" << n << " unresolved=" << survivors << std::endl;
        total += survivors;
    }
    return total != 0;
}
