// Ideal count for Q times the six-element quotient of the four-bit cube.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U = unsigned __int128;
using W = uint64_t;
string dec(U v) {
    string s;
    do {
        s += char('0' + v % 10);
        v /= 10;
    } while (v);
    reverse(s.begin(), s.end());
    return s;
}
W up[64], full, visits;
bool square;
struct Entry {
    W key, val;
};
vector<Entry> memo(1 << 21);
W ideals(W m) {
    if (!m)
        return 1;
    W h = m * 0x9e3779b97f4a7c15ULL;
    auto &e = memo[(h ^ (h >> 29)) & (memo.size() - 1)];
    if (e.key == m)
        return e.val;
    int x = __builtin_ctzll(m);
    W v = ideals(m & (m - 1)) + ideals(m & ~up[x]);
    e = {m, v};
    return v;
}
U intervals(W rem, W small, W big, W above) {
    if (!rem) {
        ++visits;
        U z = ideals(big ^ small);
        return square ? z * z : U(above) * ideals(small) * z * z;
    }
    int i = __builtin_ctzll(rem);
    return intervals(rem & (rem - 1), small | (W(1) << i), big, above) +
           intervals(rem & ~up[i], small, big, above);
}
U enumerate(W rem, W big) {
    if (!rem)
        return intervals(big, 0, big, ideals(full ^ big));
    int i = __builtin_ctzll(rem);
    return enumerate(rem & (rem - 1), big | (W(1) << i)) + enumerate(rem & ~up[i], big);
}
int main(int argc, char **argv) {
    square = argc > 1 && string(argv[1]) == "square";
    string key;
    int n;
    while (cin >> key >> n) {
        if (n >= 64)
            return 2;
        vector<vector<int>> pred(n);
        for (int i = 0; i < n; i++) {
            up[i] = W(1) << i;
            int count;
            cin >> count;
            while (count--) {
                int j;
                cin >> j;
                assert(j < i);
                pred[i].push_back(j);
            }
        }
        for (int i = n - 1; i >= 0; i--)
            for (int j : pred[i])
                up[j] |= up[i];
        fill(memo.begin(), memo.end(), Entry{});
        visits = 0;
        full = (W(1) << n) - 1;
        W k = ideals(full);
        if (k > 2000000)
            return 3; // k^6 bounds the total.
        U v = enumerate(full, 0);
        cout << key << " " << n * (square ? 4 : 6) << " " << dec(v) << " " << k << " " << visits
             << endl;
    }
}
