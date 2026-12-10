// Count nested triples and self-dual completions in at most 120 points.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using U = unsigned __int128;
using W = uint64_t;
U dn[120], up[120], db[120], full;
U bit(int i) { return U(1) << i; }
int first(U m) { return W(m) ? __builtin_ctzll(W(m)) : 64 + __builtin_ctzll(W(m >> 64)); }
int last(U m) { return m >> 64 ? 127 - __builtin_clzll(W(m >> 64)) : 63 - __builtin_clzll(W(m)); }
struct Entry {
    U key;
    W value;
};
vector<Entry> table(1 << 22);
W ideals(U m) {
    if (!m)
        return 1;
    W x = W(m) ^ W(m >> 64) * 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 29)) * 0xbf58476d1ce4e5b9ULL;
    Entry &e = table[(x ^ (x >> 31)) & (table.size() - 1)];
    if (e.key == m)
        return e.value;
    int i = first(m);
    W v = ideals(m ^ bit(i)) + ideals(m & ~up[i]);
    e = {m, v};
    return v;
}
W singles, pairsN, centers, selfdual;
U triples, twin;
void enumerate(U active, U m, U dual) {
    if (!active) {
        ++singles;
        W lo = ideals(m);
        pairsN += lo;
        triples += U(lo) * ideals(full ^ m);
        if (!(dual & m)) {
            ++centers;
            W span = ideals(full ^ (m | dual));
            selfdual += span;
            twin += U(lo) * span;
        }
        return;
    }
    int i = last(active);
    enumerate(active ^ bit(i), m, dual);
    U take = active & dn[i];
    for (U b = take; b; b &= b - 1)
        dual |= db[first(b)];
    enumerate(active ^ take, m | take, dual);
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
        if (d < 0 || d >= n || k < 0 || k > i)
            return 2;
        db[i] = bit(d);
        dn[i] = bit(i);
        while (k--) {
            int v;
            cin >> v;
            if (!cin || v < 0 || v >= i)
                return 3;
            dn[i] |= dn[v];
        }
        for (U b = dn[i]; b; b &= b - 1)
            up[first(b)] |= bit(i);
    }
    enumerate(full, 0, 0);
    if (singles != ideals(full) || singles > 4000000)
        return 4;
    cout << singles << " " << pairsN << " " << centers << " " << selfdual << " ";
    print(triples);
    cout << " ";
    print(twin);
    cout << "\n";
}
