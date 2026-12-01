// Enumerate all primitive degree-three equal-moment pairs of four-element multisets.
// Usage: templates N counts.csv templates.csv . Domain is 1 <= N <= 256.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using Quad = std::array<int, 4>;
using Count = std::int64_t;
struct Shape {
    int variance_key, skew_key, sum;
    short a, b, c;
    auto key() const {
        return std::tuple(variance_key, skew_key, sum % 4);
    }
    Quad values() const {
        return {0, a, b, c};
    }
};
int permutations(const Quad &v) {
    static constexpr int factorial[] = {1, 1, 2, 6, 24};
    int count = 24;
    for (int i = 0, j; i < 4; i = j) {
        for (j = i + 1; j < 4 && v[j] == v[i]; ++j) {
        }
        count /= factorial[j - i];
    }
    return count;
}
Count diagonal(int n) {
    // Equal multisets: partition types 4, 3+1, 2+2, 2+1+1 and 1+1+1+1.
    const Count x = n, p2 = x * (x - 1), p3 = p2 * (x - 2), p4 = p3 * (x - 3);
    return x + 34 * p2 + 72 * p3 + 24 * p4;
}
std::array<Count, 3> moments(const Quad &a) {
    std::array<Count, 3> r{};
    for (Count x : a) {
        r[0] += x;
        r[1] += x * x;
        r[2] += x * x * x;
    }
    return r;
}
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    const int limit = std::stoi(argv[1]);
    if (limit < 1 || limit > 256)
        return 2;
    std::vector<Shape> shapes;
    shapes.reserve(Count(limit) * (limit + 1) * (limit + 2) / 6);
    for (int c = 0; c < limit; ++c)
        for (int b = 0; b <= c; ++b)
            for (int a = 0; a <= b; ++a) {
                const auto [s, p2, p3] = moments({0, a, b, c});
                shapes.push_back({int(4 * p2 - s * s), int(8 * p3 - 6 * s * p2 + s * s * s),
                                  int(s), short(a), short(b), short(c)});
            }
    std::sort(shapes.begin(), shapes.end(), [](const Shape &a, const Shape &b) {
        return std::tuple(a.key(), a.sum, a.a, a.b, a.c) <
               std::tuple(b.key(), b.sum, b.a, b.b, b.c);
    });
    std::vector<std::array<Count, 2>> by_width(limit), primitive(limit);
    std::ofstream examples(argv[3]);
    if (!examples)
        return 3;
    examples << "width,centered_third_nonzero,order_weight,a1,a2,a3,a4,b1,b2,b3,b4\n";
    for (size_t i = 0, j; i < shapes.size(); i = j) {
        for (j = i + 1; j < shapes.size() && shapes[i].key() == shapes[j].key(); ++j) {
        }
        for (size_t u = i; u < j; ++u)
            for (size_t v = u + 1; v < j; ++v) {
                const Shape &high = shapes[v];
                const Shape &low = shapes[u];
                const int difference = high.sum - low.sum;
                if (difference <= 0 || difference % 4)
                    throw std::logic_error("invalid moment class");
                Quad a = high.values(), b = low.values();
                for (int &x : b)
                    x += difference / 4;
                const int width = std::max(a[3], b[3]);
                if (width >= limit)
                    continue;
                int divisor = 0;
                for (int x : a)
                    divisor = std::gcd(divisor, x);
                for (int x : b)
                    divisor = std::gcd(divisor, x);
                if (divisor != 1)
                    continue;
                if (moments(a) != moments(b))
                    throw std::logic_error("unmatched original moments");
                const int skew = high.skew_key != 0,
                          weight = 2 * permutations(a) * permutations(b);
                by_width[width][skew] += weight;
                ++primitive[width][skew];
                examples << width << ',' << skew << ',' << weight;
                for (int x : a)
                    examples << ',' << x;
                for (int x : b)
                    examples << ',' << x;
                examples << '\n';
            }
    }
    std::ofstream counts(argv[2]);
    if (!counts)
        return 3;
    counts << "N,diagonal_ordered,non_diagonal_ordered,symmetric_ordered,asymmetric_"
              "ordered,total_ordered,primitive_symmetric_to_N,primitive_asymmetric_to_N\n";
    for (int n = 1; n <= limit; ++n) {
        Count totals[2]{}, prims[2]{};
        for (int w = 1; w < n; ++w) {
            const Count k = (n - 1) / w;
            const Count translations = k * n - w * k * (k + 1) / 2;
            for (int t = 0; t < 2; ++t) {
                totals[t] += by_width[w][t] * translations;
                prims[t] += primitive[w][t];
            }
        }
        const Count off = totals[0] + totals[1], diag = diagonal(n);
        counts << n << ',' << diag << ',' << off << ',' << totals[0] << ',' << totals[1]
               << ',' << diag + off << ',' << prims[0] << ',' << prims[1] << '\n';
    }
    std::cout << shapes.size() << " normalized shapes examined\n";
}
