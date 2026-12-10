// Dense labelled cut between weights 3 and 4. All arithmetic modulo seven.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using B = uint8_t;
int k, joinId[101][101], dual[101], reqs[8];
vector<pair<int, int>> links;
void above(vector<B> &v, int d) {
    size_t stride = 1;
    for (int col = 0; col < d; col++) {
        for (size_t a = 0; a < v.size(); a += stride * k) {
            for (auto [lo, hi] : links) {
                B *l = &v[a + lo * stride], *h = &v[a + hi * stride];
                for (size_t j = 0; j < stride; j++) {
                    B sum = l[j] + h[j];
                    l[j] = sum >= 7 ? sum - 7 : sum;
                }
            }
        }
        stride *= k;
    }
}
struct Key {
    int lo[8], hi[8];
    // Cache just the first four positions. The final position varies fastest.
    void init(const int x[5]) {
        for (int j = 0; j < 8; j++) {
            lo[j] = hi[j] = 0;
            for (int i = 0; i < 4; i++)
                if ((reqs[j] >> i) & 1) {
                    lo[j] = joinId[lo[j]][x[i]];
                    hi[j] = joinId[hi[j]][dual[x[i]]];
                }
        }
    }
};
void solve(int n) {
    int rev[20], pred[20];
    assert(0 < n && n <= 20);
    for (int i = 0; i < n; i++) {
        cin >> rev[i] >> pred[i];
        assert(cin && rev[i] >= 0 && rev[i] < n && (pred[i] >> i) == 0);
    }
    for (auto &r : reqs) {
        cin >> r;
        assert(0 < r && r < 32);
    }
    vector<int> ideals{0}, idx(1 << n, -1);
    for (int i = 0; i < n; i++) {
        int l = ideals.size();
        for (int j = 0; j < l; j++)
            if ((pred[i] & ~ideals[j]) == 0)
                ideals.push_back(ideals[j] | (1 << i));
    }
    k = ideals.size();
    assert(k <= 101);
    for (int i = 0; i < k; i++)
        idx[ideals[i]] = i;
    links.clear();
    for (int j = n - 1; j >= 0; j--)
        for (int i = 0; i < k; i++)
            if (!(ideals[i] >> j & 1) && !(pred[j] & ~ideals[i]))
                links.emplace_back(i, idx[ideals[i] | (1 << j)]);
    for (int i = 0; i < k; i++) {
        int m = 0;
        for (int j = 0; j < n; j++)
            if (!(ideals[i] >> j & 1))
                m |= 1 << rev[j];
        dual[i] = idx[m];
        assert(dual[i] >= 0);
        for (int j = 0; j < k; j++)
            joinId[i][j] = idx[ideals[i] | ideals[j]];
    }
    vector<B> w(k);
    for (int i = 0; i < k; i++)
        for (int j = 0; j < k; j++)
            if (joinId[i][j] == j)
                for (int l = 0; l < k; l++)
                    if (joinId[j][l] == l)
                        w[i] = (w[i] + 1) % 7;
    vector<B> z(k * k * k);
    for (int i = 0; i < k; i++)
        for (int j = 0; j < k; j++)
            for (int l = 0; l < k; l++)
                z[(i * k + j) * k + l] = w[joinId[joinId[i][j]][l]];
    above(z, 3);
    vector<B> table(size_t(k) * k * k * k * k);
    // Pass 0 tabulates the lower half. Pass 1 combines it with the dual half.
    for (int pass = 0; pass < 2; pass++) {
        size_t cursor = 0;
        uint64_t sum = 0;
        for (int a = 0; a < k; a++)
            for (int b = 0; b < k; b++)
                for (int c = 0; c < k; c++)
                    for (int d = 0; d < k; d++) {
                        int x[5] = {a, b, c, d, 0};
                        Key key;
                        key.init(x);
                        for (int e = 0; e < k; e++) {
                            int m = 0;
                            for (int j = 0; j < 3; j++)
                                m = m * k + ((reqs[j] & 16) ? joinId[key.lo[j]][e] : key.lo[j]);
                            if (!pass)
                                table[cursor++] = z[m];
                            else if (z[m]) {
                                size_t pos = 0;
                                for (int j = 3; j < 8; j++)
                                    pos = pos * k +
                                          ((reqs[j] & 16) ? joinId[key.hi[j]][dual[e]] : key.hi[j]);
                                sum += z[m] * table[pos];
                            }
                        }
                    }
        if (!pass) {
            assert(cursor == table.size());
            cout << n << " labels " << cursor << endl;
            above(table, 5);
        } else
            cout << n << " residue " << sum % 7 << endl;
    }
}
int main() {
    int n;
    while (cin >> n)
        solve(n);
}
