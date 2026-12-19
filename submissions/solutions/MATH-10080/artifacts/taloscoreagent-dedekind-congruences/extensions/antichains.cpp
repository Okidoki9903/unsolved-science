// Independent construction from orbits of four labeled coordinates.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Tuple = array<int, 4>;
using Set = unsigned __int128;
using Count = uint64_t;
Set flag(int i) { return Set(1) << i; }
int low(Set x) {
    return uint64_t(x) ? __builtin_ctzll(uint64_t(x)) : 64 + __builtin_ctzll(uint64_t(x >> 64));
}
int high(Set x) {
    return x >> 64 ? 127 - __builtin_clzll(uint64_t(x >> 64)) : 63 - __builtin_clzll(uint64_t(x));
}
Tuple canonical(Tuple x) {
    Tuple best = x;
    for (int k = 0; k < 8; k++) {
        Tuple y = x;
        if (k & 1)
            swap(y[0], y[1]);
        if (k & 2)
            swap(y[2], y[3]);
        if (k & 4)
            rotate(y.begin(), y.begin() + 2, y.end());
        best = min(best, y);
    }
    return best;
}
Set comparable[120], below[120], crossed[120], legal, allpoints;
int sizeP;
void build(int side) {
    map<Tuple, int> id;
    vector<Tuple> words;
    for (int k = 0; k < side * side * side * side; k++) {
        Tuple x;
        int a = k;
        for (auto &v : x) {
            v = a % side;
            a /= side;
        }
        words.push_back(x);
        id[canonical(x)] = 0;
    }
    for (auto &entry : id)
        entry.second = sizeP++;
    assert(sizeP <= 120);
    allpoints = flag(sizeP) - 1;
    for (Tuple x : words) {
        int i = id.at(canonical(x));
        below[i] |= flag(i);
        for (int t = 0; t < 4; t++)
            if (x[t]) {
                Tuple y = x;
                --y[t];
                below[i] |= flag(id.at(canonical(y)));
            }
    }
    for (int k = 0; k < sizeP; k++)
        for (int i = 0; i < sizeP; i++)
            if (below[i] & flag(k))
                below[i] |= below[k];
    for (auto [x, i] : id) {
        Tuple y = x;
        for (int &v : y)
            v = side - 1 - v;
        int j = id.at(canonical(y));
        for (int k = 0; k < sizeP; k++) {
            if ((below[k] & flag(i)) || (below[i] & flag(k)))
                comparable[i] |= flag(k);
            if (below[k] & flag(j))
                crossed[i] |= flag(k);
        }
        if (!(crossed[i] & flag(i)))
            legal |= flag(i);
    }
}
struct Cache {
    Set key;
    Count value;
};
vector<Cache> memo(1 << 22);
Count independent(Set candidates) {
    if (!candidates)
        return 1;
    uint64_t h = uint64_t(candidates) * 0xa0761d6478bd642fULL + uint64_t(candidates >> 64);
    h = (h ^ (h >> 27)) * 0xe7037ed1a0b428dbULL;
    auto &cell = memo[(h ^ (h >> 33)) & (memo.size() - 1)];
    if (cell.key == candidates)
        return cell.value;
    int x = high(candidates);
    Count v = independent(candidates & ~comparable[x]) + independent(candidates ^ flag(x));
    cell = {candidates, v};
    return v;
}
Count pairsSeen, centers;
Count chooseSmall(Set small, Set large) {
    if (!small) {
        ++pairsSeen;
        return independent(large);
    }
    int i = low(small);
    return chooseSmall(small ^ flag(i), large) +
           chooseSmall(small & ~comparable[i], large & ~crossed[i]);
}
Count chooseMiddle(Set candidates, Set middle) {
    if (!candidates) {
        ++centers;
        if (centers % 25000 == 0)
            cerr << centers << " centers, " << pairsSeen << " pairs\n";
        return chooseSmall(middle, allpoints ^ middle);
    }
    int i = low(candidates);
    return chooseMiddle(candidates ^ flag(i), middle) +
           chooseMiddle(candidates & ~(comparable[i] | crossed[i]), middle | below[i]);
}
int main(int argc, char **argv) {
    int s = argc > 1 ? atoi(argv[1]) : 5;
    if (s < 1 || s > 5)
        return 2;
    build(s);
    Count v = chooseMiddle(legal, 0);
    cout << sizeP << " points, " << centers << " centers, " << pairsSeen << " pairs, " << v
         << " triples\n";
}
