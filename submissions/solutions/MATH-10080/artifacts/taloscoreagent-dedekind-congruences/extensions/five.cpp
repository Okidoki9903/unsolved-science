// Independent enumeration by a list of ideals and the edges between them.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U = unsigned __int128;
using W = uint64_t;
U bit(int i) { return U(1) << i; }
int low(U m) { return W(m) ? __builtin_ctzll(W(m)) : 64 + __builtin_ctzll(W(m >> 64)); }
struct Hash {
    size_t operator()(U x) const {
        W h = W(x) * 0x9e3779b97f4a7c15ULL + W(x >> 64);
        h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
        return h ^ (h >> 31);
    }
};
U down[120], up[120], opposite[120], full;
vector<U> ideals, dual;
unordered_map<U, int, Hash> indexOf;
vector<pair<int, int>> edges[120];
void visit(U rest, U chosen, U maxima, U rev) {
    if (!rest) {
        int id = ideals.size();
        if (id >= 4000000 || !indexOf.emplace(chosen, id).second)
            throw runtime_error("ideal bound");
        ideals.push_back(chosen);
        dual.push_back(full ^ rev);
        // Exclude-first search visits every proper subideal earlier.
        for (U b = maxima; b; b &= b - 1) {
            int j = low(b);
            edges[j].emplace_back(indexOf.at(chosen ^ bit(j)), id);
        }
        return;
    }
    int i = low(rest);
    visit(rest & ~up[i], chosen, maxima, rev);
    U next = rest ^ bit(i);
    visit(next, chosen | bit(i), (maxima & ~down[i]) | bit(i), rev | opposite[i]);
}
void print(U x) {
    if (x >= 10)
        print(x / 10);
    cout << char('0' + x % 10);
}
int main() {
    int n;
    if (!(cin >> n) || n < 1 || n > 120)
        return 1;
    full = bit(n) - 1;

    for (int i = 0; i < n; i++) {
        int d, k;
        cin >> d >> k;
        if (!cin || d < 0 || d >= n || k < 0 || k > i)
            return 2;
        opposite[i] = bit(d);
        down[i] = bit(i);
        while (k--) {
            int j;
            cin >> j;
            if (!cin || j < 0 || j >= i)
                return 3;
            down[i] |= down[j];
        }
        for (U b = down[i]; b; b &= b - 1)
            up[low(b)] |= bit(i);
    }
    indexOf.reserve(4000000);
    visit(full, 0, 0, 0);
    vector<W> values(ideals.size(), 1);
    // In each pass add missing points in the unique increasing order.
    for (int pass = 0; pass < 2; pass++) {
        for (int j = 0; j < n; j++) {
            for (auto [a, b] : edges[j])
                values[b] += values[a];
        }
    }
    U five = 0, twist = 0;
    for (size_t i = 0; i < values.size(); i++) {
        five += U(values[i]) * values[indexOf.at(dual[i])];
        twist += values[indexOf.at(dual[i] & ideals[i])];
    }
    print(five);
    cout << " ";
    print(twist);
    cout << "\n";
}
