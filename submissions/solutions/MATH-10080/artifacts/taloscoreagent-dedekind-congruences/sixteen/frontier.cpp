// Count lower ideals in a single pass through a linear extension.
// Each state records the future points forbidden by an earlier omission.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
using Mask = std::array<Word, 4>;
struct Hash {
    std::size_t operator()(const Mask& a) const {
        Word v = 0;
        for (Word x : a) v = (v + x) * 0x9e3779b97f4a7c15ULL;
        v ^= v >> 31;
        v *= 0xbf58476d1ce4e5b9ULL;
        return v ^ (v >> 27);
    }
};

using States = std::unordered_map<Mask, Word, Hash>;
void add(States& dst, const Mask& mask, Word count) {
    Word& old = dst[mask];
    if (old > UINT64_MAX - count) throw std::overflow_error("ideal count");
    old += count;
}

int main() {
    std::string key;
    int n;
    while (std::cin >> key >> n) {
        if (n < 1 || n > 256) return 1;
        std::vector<std::vector<int>> pred(n);
        std::vector<Mask> up(n, Mask{});
        for (int i = 0; i < n; ++i) {
            int size;
            if (!(std::cin >> size) || size < 0 || size > i) return 2;
            for (int s = 0; s < size; ++s) {
                int p;
                if (!(std::cin >> p) || p < 0 || p >= i) return 3;
                pred[i].push_back(p);
            }
        }
        for (int i = n - 1; i >= 0; --i) {
            for (int p : pred[i]) {
                up[p][i / 64] |= Word(1) << (i % 64);
                for (int j = 0; j < 4; ++j) up[p][j] |= up[i][j];
            }
        }
        States states, next;
        states[Mask{}] = 1;
        for (int i = 0; i < n; ++i) {
            next.clear();
            Word bit = Word(1) << (i % 64);
            for (const auto& row : states) {
                Mask a = row.first;
                if (a[i / 64] & bit) {
                    a[i / 64] ^= bit;
                } else {
                    add(next, a, row.second);
                    for (int j = 0; j < 4; ++j) a[j] |= up[i][j];
                }
                add(next, a, row.second);
            }
            states.swap(next);
        }
        if (states.size() != 1 || states.begin()->first != Mask{}) return 4;
        std::cout << key << " " << n << " " << states.begin()->second << std::endl;
    }
}
