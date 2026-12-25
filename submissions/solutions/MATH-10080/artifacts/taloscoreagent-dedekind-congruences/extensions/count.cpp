// Count antichains by deletion in a linear extension of an orbit poset.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = unsigned __int128;
using W = uint64_t;
using Bits = array<W, 4>;
Bits flag(int i) {
    Bits m{};
    m[i / 64] = 1ull << (i % 64);
    return m;
}
Bits operator|(Bits a, Bits b) {
    for (int i = 0; i < 4; i++)
        a[i] |= b[i];
    return a;
}
Bits operator-(Bits a, Bits b) {
    for (int i = 0; i < 4; i++)
        a[i] &= ~b[i];
    return a;
}
int first(Bits a) {
    for (int i = 0; i < 4; i++)
        if (a[i])
            return i * 64 + __builtin_ctzll(a[i]);
    return -1;
}
int last(Bits a) {
    for (int i = 3; i >= 0; i--)
        if (a[i])
            return i * 64 + 63 - __builtin_clzll(a[i]);
    return -1;
}
W hashbits(Bits a) {
    W h = (a[0] * 0x243f6a8885a308d3ULL + a[1] * 0x9e3779b97f4a7c15ULL) ^
          (a[2] * 0xd6e8feb86659fd93ULL + a[3] * 0x94d049bb133111ebULL);
    h = (h ^ (h >> 29)) * 0xbf58476d1ce4e5b9ULL;
    return h ^ (h >> 31);
}
string dec(U v) {
    string s;
    do {
        s += char('0' + v % 10);
        v /= 10;
    } while (v);
    reverse(s.begin(), s.end());
    return s;
}
struct Entry {
    Bits mask;
    U value;
};
vector<Entry> memo;
Bits adj[256], one[256];
W misses = 0, limit;
bool forwardOrder;
U solve(Bits m) {
    int i = forwardOrder ? first(m) : last(m);
    if (i < 0)
        return 1;
    Entry &e = memo[hashbits(m) & (memo.size() - 1)];
    if (e.mask == m)
        return e.value;
    if (++misses > limit)
        throw runtime_error("budget");
    U a = solve(m - one[i]), b = solve(m - adj[i]);
    if (~a < b)
        throw overflow_error("total");
    e = {m, a + b};
    return a + b;
}
int main(int argc, char **argv) {
    bool graph = argc > 4 && string(argv[4]) == "graph";
    int k = argc > 1 ? atoi(argv[1]) : 22;
    forwardOrder = argc > 2 && atoi(argv[2]);
    limit = argc > 3 ? stoull(argv[3]) : 500000000;
    memo.resize(1ull << k);
    string name;
    int n;
    while (cin >> name >> n) {
        if (n > 256)
            return 2;
        Bits full{};
        for (int i = 0; i < n; i++) {
            one[i] = flag(i);
            adj[i] = one[i];
            full = full | one[i];
            int count;
            cin >> count;
            for (int j = 0; j < count; j++) {
                int y;
                cin >> y;
                if (y >= i || y < 0)
                    return 3;
                adj[i] = adj[i] | (graph ? one[y] : adj[y]);
            }
        }
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++)
                if ((adj[i][j / 64] >> (j % 64)) & 1)
                    adj[j] = adj[j] | one[i];
        fill(memo.begin(), memo.end(), Entry{});
        auto t = chrono::steady_clock::now();
        misses = 0;
        string value;
        try {
            value = dec(solve(full));
        } catch (const exception &ex) {
            value = ex.what();
        }
        cout << name << " " << n << " " << value << " " << misses << " "
             << chrono::duration<double>(chrono::steady_clock::now() - t).count() << endl;
    }
}
