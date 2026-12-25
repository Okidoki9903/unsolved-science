// Pair ideals by their union and intersection. No subset-interval enumeration.
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>
using namespace std;
using W = uint64_t;
using U = unsigned __int128;
string dec(U v) {
    string s;
    do {
        s += char('0' + v % 10);
        v /= 10;
    } while (v);
    reverse(s.begin(), s.end());
    return s;
}
const int cap = 1 << 21;
W keys[cap], up[64], full;
int ids[cap], n;
vector<W> masks;
int slot(W x) {
    W t = x * 0x9e3779b97f4a7c15ULL;
    int j = (t ^ (t >> 31)) & (cap - 1);
    while (ids[j] && keys[j] != x)
        j = (j + 1) & (cap - 1);
    return j;
}
int idx(W x) {
    int j = slot(x);
    assert(ids[j]);
    return ids[j] - 1;
}
void generate(W rem, W x) {
    if (!rem) {
        assert(masks.size() < 540000);
        int j = slot(x);
        assert(!ids[j]);
        keys[j] = x;
        masks.push_back(x);
        ids[j] = masks.size();
        return;
    }
    int i = __builtin_ctzll(rem);
    generate(rem & ~up[i], x);
    generate(rem & (rem - 1), x | (W(1) << i));
}
vector<pair<int, int>> edges;
template <class T> vector<T> zeta(vector<T> f) {
    for (auto [i, j] : edges)
        f[j] += f[i];
    return f;
}
int main(int argc, char **argv) {
    int nt = argc > 1 ? stoi(argv[1]) : 4;
    assert(nt > 0 && nt <= 32);
    // Read the quotient of two factors, plus the reversing permutation.
    if (!(cin >> n) || n < 1 || n > 64)
        return 1;
    full = ~W(0) >> (64 - n);
    vector<int> rev(n);
    for (int i = 0; i < n; i++) {
        cin >> rev[i] >> up[i];
        assert(cin && rev[i] >= 0 && rev[i] < n && (up[i] >> i & 1) &&
               !(up[i] & ((W(1) << i) - 1)));
    }
    generate(full, 0);
    int k = masks.size();
    assert(k <= 540000);
    vector<int> star(k);
    for (int i = 0; i < k; i++) {
        W m = full;
        for (int j = 0; j < n; j++)
            if ((masks[i] >> j) & 1)
                m ^= W(1) << rev[j];
        star[i] = idx(m);
    }
    for (int j = 0; j < n; j++)
        for (int i = 0; i < k; i++)
            if ((masks[i] & up[j]) == (W(1) << j))
                edges.emplace_back(idx(masks[i] ^ (W(1) << j)), i);
    auto down = zeta(vector<W>(k, 1)), w = zeta(down);
    W pairs = w[idx(full)];
    assert(U(k) * k * k <= ~W(0));
    cout << "ideals " << k << " pairs " << pairs << " covers " << edges.size() << endl;
    // Per-thread distributions of the union, weighted by w(intersection).
    vector<vector<U>> part(nt, vector<U>(k));
    vector<U> sq(nt);
    atomic<int> next{0};
    vector<thread> workers;
    for (int t = 0; t < nt; t++)
        workers.emplace_back([&, t] {
            auto &v = part[t];
            U s = 0;
            for (;;) {
                int i = next++;
                if (i >= k)
                    break;
                W x = masks[i];
                for (int j = 0; j <= i; j++) {
                    W y = masks[j], mult = (i == j ? 1 : 2);
                    int a = idx(x & y), b = idx(x | y);
                    v[b] += mult * w[a];
                    s += mult * down[a] * down[star[b]];
                }
            }
            sq[t] = s;
        });
    for (auto &wkr : workers)
        wkr.join();
    vector<U> h(k);
    U square = 0;
    for (int t = 0; t < nt; t++) {
        square += sq[t];
        for (int j = 0; j < k; j++)
            h[j] += part[t][j];
    }
    auto f = zeta(h);
    U total = 0;
    for (int j = 0; j < k; j++) {
        U y = f[star[j]];
        assert(!y || h[j] <= (~U(0) - total) / y);
        total += h[j] * y;
    }
    cout << "square " << dec(square) << " doubled " << dec(total) << " residues " << int(square % 5)
         << " " << int(total % 5) << endl;
}
