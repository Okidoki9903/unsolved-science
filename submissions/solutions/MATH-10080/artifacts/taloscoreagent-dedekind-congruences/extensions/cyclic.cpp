// Exact ideal counts for the cyclic quotient of Boolean lattices through B_11.
// Usage: ./cyclic 11 [reverse]
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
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
U plusChecked(U a, U b) {
    if (a > ~U(0) - b)
        throw overflow_error("sum");
    return a + b;
}
U timesChecked(U a, U b) {
    if (b && a > ~U(0) / b)
        throw overflow_error("product");
    return a * b;
}
int n;
int rot(int x) { return (x >> 1) | ((x & 1) << (n - 1)); }
int rep(int x) {
    int r = x;
    for (int i = 1; i < n; i++) {
        x = rot(x);
        r = min(r, x);
    }
    return r;
}
bool le(int x, int y) {
    for (int i = 0; i < n; i++) {
        if ((x & y) == x)
            return true;
        x = rot(x);
    }
    return false;
}
vector<int> L[12];
int high(U x) { return x >> 64 ? 127 - __builtin_clzll(W(x >> 64)) : 63 - __builtin_clzll(W(x)); }
struct Entry {
    U key = 0, value = 0;
};
struct Side {
    vector<int> nodes;
    vector<U> adj;
    vector<W> need;
    vector<Entry> memo;
    W base;
    int width;
    Side(int start, int dir) {
        for (int k = start; k >= 0 && k <= n; k += dir)
            for (int i : L[k])
                nodes.push_back(i);
        width = L[start].size();
        if (nodes.size() > 127 || width >= 64)
            throw runtime_error("size");
        base = (W(1) << width) - 1;
        for (int x : nodes) {
            U a = 0;
            for (size_t i = 0; i < nodes.size(); i++)
                if (le(x, nodes[i]) || le(nodes[i], x))
                    a |= U(1) << i;
            adj.push_back(a);
            need.push_back(a & base);
        }
        memo.resize(1u << (n == 11 ? 22 : 15));
    }
    U independent(U v) {
        if (!(v & ~U(base)))
            return U(1) << __builtin_popcountll(W(v));
        W hash = (W(v) ^ W(v >> 64) * 0x9e3779b97f4a7c15ULL);
        hash = (hash ^ (hash >> 32)) * 0xbf58476d1ce4e5b9ULL;
        Entry &entry = memo[(hash ^ (hash >> 29)) & (memo.size() - 1)];
        if (entry.key == v)
            return entry.value;
        int p = high(v);
        U value = plusChecked(independent(v ^ (U(1) << p)), independent(v & ~adj[p]));
        entry = {v, value};
        return value;
    }
    U ways(W mask) {
        U free = mask;
        for (size_t i = width; i < nodes.size(); i++)
            if (!(need[i] & ~mask))
                free |= U(1) << i;
        return independent(free);
    }
};
struct State {
    W a, b, ways;
    bool operator<(const State &s) const { return a < s.a || (a == s.a && b < s.b); }
};
int main(int argc, char **argv) {
    n = argc > 1 ? atoi(argv[1]) : 11;
    if (n < 2 || n > 11)
        return 2;
    for (int x = 0; x < (1 << n); x++)
        if (rep(x) == x)
            L[__builtin_popcount(x)].push_back(x);
    int cut = n / 2;
    Side lo(cut - 1, -1), hi(cut + 1, 1);
    if (argc > 2)
        reverse(L[cut].begin(), L[cut].end());
    vector<State> v{{lo.base, hi.base, 1}};
    auto start = chrono::steady_clock::now();
    int stage = 0;
    for (int x : L[cut]) {
        W a = 0, b = 0;
        for (int j = 0; j < lo.width; j++)
            if (le(lo.nodes[j], x))
                a |= W(1) << j;
        for (int j = 0; j < hi.width; j++)
            if (le(x, hi.nodes[j]))
                b |= W(1) << j;
        auto size = v.size();
        if (size > 150000000)
            throw runtime_error("state limit");
        v.resize(size * 2);
        for (size_t j = 0; j < size; j++) {
            v[j + size] = {v[j].a, v[j].b & ~b, v[j].ways};
            v[j].a &= ~a;
        }
        sort(v.begin(), v.end());
        size_t out = 0;
        for (const auto &s : v) {
            if (out && v[out - 1].a == s.a && v[out - 1].b == s.b)
                v[out - 1].ways += s.ways;
            else
                v[out++] = s;
        }
        v.resize(out);
        cerr << ++stage << " " << v.size() << " "
             << chrono::duration<double>(chrono::steady_clock::now() - start).count() << "s\n";
    }
    U total = 0;
    W seen = 0;
    for (auto s : v) {
        seen += s.ways;
        total = plusChecked(total, timesChecked(s.ways, timesChecked(lo.ways(s.a), hi.ways(s.b))));
    }
    if (seen != (W(1) << L[cut].size()))
        throw runtime_error("missing assignments");
    cout << "n=" << n << " assignments=" << seen << " cyclic=" << dec(total)
         << " residue=" << dec(total % n) << endl;
}
