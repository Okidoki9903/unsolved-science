// Independent count by intervals and a Möbius inversion over the ideals.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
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
struct Entry {
    W mask, ways;
};
vector<Entry> memo(1 << 21);
W lowerMask[64], full, visits;
int rev[64];
unordered_map<W, int> indexOf;
vector<W> all;
W ideals(W rem) {
    if (rem == 0)
        return 1;
    W h = rem * 0xd6e8feb86659fd93ULL;
    auto &e = memo[(h ^ (h >> 27)) & (memo.size() - 1)];
    if (e.mask == rem)
        return e.ways;
    int i = 63 - __builtin_clzll(rem);
    W value = ideals(rem ^ (W(1) << i)) + ideals(rem & ~lowerMask[i]);
    e = {rem, value};
    return value;
}
void listAll(W rem, W x) {
    if (rem == 0) {
        indexOf[x] = all.size();
        all.push_back(x);
        return;
    }
    int i = 63 - __builtin_clzll(rem);
    listAll(rem ^ (W(1) << i), x);
    listAll(rem & ~lowerMask[i], x | (rem & lowerMask[i]));
}
U square = 0;
U intervals(W rem, W x, W hi) {
    if (!rem) {
        visits++;
        // Each of two independent intermediate ideals lies in [x,hi].
        W k = ideals(hi ^ x);
        square += U(k) * k;
        return k * k * ideals(x);
    }
    int i = 63 - __builtin_clzll(rem);
    return intervals(rem ^ (W(1) << i), x, hi) +
           intervals(rem & ~lowerMask[i], x | (rem & lowerMask[i]), hi);
}
int main() {
    int n;
    if (!(cin >> n) || n < 1 || n > 64)
        return 1;
    full = ~W(0) >> (64 - n);
    for (int i = 0; i < n; i++) {
        int cnt;
        cin >> rev[i] >> cnt;
        assert(cin && rev[i] >= 0 && rev[i] < n && cnt >= 0 && cnt <= i);
        lowerMask[i] = W(1) << i;
        while (cnt--) {
            int j;
            cin >> j;
            assert(cin && j >= 0 && j < i);
            lowerMask[i] |= lowerMask[j];
        }
    }
    assert(ideals(full) <= 540000);
    listAll(full, 0);
    int k = all.size();
    assert(k == int(ideals(full)));
    W pairs = 0;
    for (W x : all)
        pairs += ideals(x);
    assert(U(k) * k * k <= ~W(0));
    int ng;
    cin >> ng;
    assert(ng >= 0 && ng <= 8);
    vector<vector<int>> perm(ng, vector<int>(n));
    auto image = [](W x, const vector<int> &p) {
        W y = 0;
        while (x) {
            int i = __builtin_ctzll(x);
            x &= x - 1;
            y |= W(1) << p[i];
        }
        return y;
    };
    for (auto &p : perm) {
        for (int &x : p) {
            cin >> x;
            assert(x >= 0 && x < n);
        }
        assert(image(full, p) == full);
        for (int i = 0; i < n; i++)
            assert(image(lowerMask[i], p) == lowerMask[p[i]]);
    }
    vector<U> f(k);
    W totalVisits = 0;
    U totalSquare = 0;
    for (int j = 0; j < k; j++)
        if (!f[j]) {
            visits = 0;
            square = 0;
            f[j] = intervals(all[j], 0, all[j]);
            vector<int> orbit{j};
            for (size_t t = 0; t < orbit.size(); t++)
                for (const auto &p : perm) {
                    int y = indexOf.at(image(all[orbit[t]], p));
                    if (!f[y]) {
                        f[y] = f[j];
                        orbit.push_back(y);
                    }
                    assert(f[y] == f[j]);
                }
            totalVisits += visits * orbit.size();
            totalSquare += square * orbit.size();
        }
    // Undo the ideal zeta transform in reverse linear extension order.
    auto h = f;
    for (int bit = n - 1; bit >= 0; bit--) {
        W m = W(1) << bit;
        for (int i = 0; i < k; i++)
            if (!(all[i] & m) && (all[i] & lowerMask[bit]) == (lowerMask[bit] ^ m)) {
                int j = indexOf.at(all[i] | m);
                assert(h[j] >= h[i]);
                h[j] -= h[i];
            }
    }
    U result = 0;
    for (int i = 0; i < k; i++) {
        W other = full;
        for (int bit = 0; bit < n; bit++)
            if ((all[i] >> bit) & 1)
                other ^= W(1) << rev[bit];
        U y = f[indexOf.at(other)];
        assert(!y || h[i] <= (~U(0) - result) / y);
        result += h[i] * y;
    }
    assert(totalVisits == pairs);
    cout << "ideals " << k << " pairs " << pairs << " square " << dec(totalSquare) << " doubled "
         << dec(result) << endl;
}
