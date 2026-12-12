// Count self-dual ideals after reducing the first sixteen bits.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U = unsigned __int128;
using W = uint64_t;
using Point = array<int, 4>;
bool le(Point a, Point b) {
    return ((a[0] <= b[0] && a[1] <= b[1]) && (a[2] <= b[2] && a[3] <= b[3])) ||
           ((a[0] <= b[2] && a[1] <= b[3]) && (a[2] <= b[0] && a[3] <= b[1]));
}
Point dual(Point a) {
    Point b = {4 - a[1], 4 - a[0], 4 - a[3], 4 - a[2]};
    if (make_pair(b[0], b[1]) > make_pair(b[2], b[3])) {
        swap(b[0], b[2]);
        swap(b[1], b[3]);
    }
    return b;
}
int first(U m) { return W(m) ? __builtin_ctzll(W(m)) : 64 + __builtin_ctzll(W(m >> 64)); }
int last(U m) { return m >> 64 ? 127 - __builtin_clzll(W(m >> 64)) : 63 - __builtin_clzll(W(m)); }
U bit(int i) { return U(1) << i; }
U dn[120], up[120], db[120], allowed, full;
int n;
void init(int side) {
    vector<Point> p;
    for (int a = 0; a < side; a++)
        for (int b = a; b < side; b++)
            for (int c = a; c < side; c++)
                for (int d = c; d < side; d++)
                    if (a < c || b <= d)
                        p.push_back({a, b, c, d});
    auto rank = [](Point a) { return a[0] + a[1] + a[2] + a[3]; };
    sort(p.begin(), p.end(),
         [&](Point a, Point b) { return rank(a) != rank(b) ? rank(a) < rank(b) : a < b; });
    n = p.size();
    full = bit(n) - 1;
    for (int i = 0; i < n; i++) {
        Point q = dual(p[i]);
        for (int &v : q)
            v -= 5 - side;
        for (int j = 0; j < n; j++) {
            if (le(p[i], p[j])) {
                up[i] |= bit(j);
                dn[j] |= bit(i);
            }
            if (p[j] == q)
                db[i] = bit(j);
        }
        assert(db[i]);
        if (!le(q, p[i]))
            allowed |= bit(i);
    }
}
struct Entry {
    U m;
    W val;
};
vector<Entry> table;
W calls, miss;
W ideals(U m) {
    if (!m)
        return 1;
    ++calls;
    W x = W(m) ^ W(m >> 64) * 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 29)) * 0xbf58476d1ce4e5b9ULL;
    Entry &e = table[(x ^ (x >> 31)) & (table.size() - 1)];
    if (e.m == m)
        return e.val;
    ++miss;
    int i = first(m);
    W v = ideals(m ^ bit(i)) + ideals(m & ~up[i]);
    e = {m, v};
    return v;
}
vector<pair<U, U>> middles;
void mid(U available, U m, U top) {
    if (!available) {
        middles.push_back({m, top});
        return;
    }
    int i = last(available);
    mid(available ^ bit(i), m, top);
    U b = dn[i] & available;
    U z = b;
    while (z) {
        top &= ~db[first(z)];
        z &= z - 1;
    }
    mid(available & ~(b | up[first(db[i])]), m | b, top);
}
W leaves;
W sum(U a, U b) {
    if (!a) {
        ++leaves;
        return ideals(b);
    }
    int i = last(a);
    return sum(a ^ bit(i), b) + sum(a & ~dn[i], b & ~dn[i]);
}
int main(int argc, char **argv) {
    int side = argc > 1 ? atoi(argv[1]) : 5;
    if (side < 1 || side > 5)
        return 2;
    init(side);
    table.resize(1 << 22);
    mid(allowed, 0, full);
    W work = 0, total = 0;
    for (auto [m, b] : middles) {
        work += ideals(m);
        assert((m & b) == m);
    }
    if (work > UINT64_MAX / ideals(full))
        throw overflow_error("triple bound");
    cerr << n << " points, " << middles.size() << " middles, " << work << " lower pairs\n";
    auto start = chrono::steady_clock::now();
    int k = 0;
    for (auto [m, b] : middles) {
        total += sum(m, b);
        if (++k % 10000 == 0)
            cerr << k << " " << leaves << " " << miss << " " << calls << " "
                 << chrono::duration<double>(chrono::steady_clock::now() - start).count() << "s\n";
    }
    cout << total << " fixed triples; parity " << total % 2 << endl;
}
