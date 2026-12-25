// Independent count by the three uncentered power sums, grouped by the first sum.
// Usage: direct_count N counts.csv . Each nondecreasing quadruple is visited once.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <tuple>
#include <vector>
struct Row {
    int square_sum, cube_sum, last, multiplicity;
};
using Count = std::int64_t;
int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    const int n = std::stoi(argv[1]);
    if (n < 1 || n > 256)
        return 2;
    std::vector<int> sq(n + 1), cu(n + 1);
    for (int i = 1; i <= n; ++i) {
        sq[i] = i * i;
        cu[i] = sq[i] * i;
    }
    std::vector<std::array<Count, 3>> added(n + 1);
    std::vector<Row> rows;
    Count visited = 0;
    for (int sum = 4; sum <= 4 * n; ++sum) {
        rows.clear();
        for (int a = std::max(1, sum - 3 * n); a <= sum / 4; ++a)
            for (int b = std::max(a, sum - a - 2 * n); b <= (sum - a) / 3; ++b)
                for (int c = std::max(b, sum - a - b - n); c <= (sum - a - b) / 2; ++c) {
                    const int d = sum - a - b - c, matches = (a == b) + (b == c) + (c == d);
                    int orders = 24;
                    if (matches == 1)
                        orders = 12;
                    if (matches == 2)
                        orders = (b == c ? 4 : 6);
                    if (matches == 3)
                        orders = 1;
                    rows.push_back({sq[a] + sq[b] + sq[c] + sq[d],
                                    cu[a] + cu[b] + cu[c] + cu[d], d, orders});
                    added[d][0] += orders * orders;
                }
        visited += rows.size();
        std::sort(rows.begin(), rows.end(), [](const Row &a, const Row &b) {
            return std::tie(a.square_sum, a.cube_sum) < std::tie(b.square_sum, b.cube_sum);
        });
        for (size_t i = 0, j; i < rows.size(); i = j) {
            for (j = i + 1; j < rows.size() && rows[i].square_sum == rows[j].square_sum &&
                            rows[i].cube_sum == rows[j].cube_sum;
                 ++j) {
            }
            const Count s = sum;
            const bool asymmetric =
                8LL * rows[i].cube_sum - 6 * s * rows[i].square_sum + s * s * s != 0;
            for (size_t a = i; a < j; ++a)
                for (size_t b = a + 1; b < j; ++b)
                    added[std::max(rows[a].last, rows[b].last)][1 + asymmetric] +=
                        2 * rows[a].multiplicity * rows[b].multiplicity;
        }
    }
    std::ofstream out(argv[2]);
    if (!out)
        return 3;
    out << "N,diagonal_ordered,non_diagonal_ordered,symmetric_ordered,asymmetric_ordered,"
           "total_ordered\n";
    std::array<Count, 3> t{};
    for (int k = 1; k <= n; ++k) {
        for (int j = 0; j < 3; ++j)
            t[j] += added[k][j];
        out << k << ',' << t[0] << ',' << t[1] + t[2] << ',' << t[1] << ',' << t[2] << ','
            << t[0] + t[1] + t[2] << '\n';
    }
    std::cout << visited << " unshifted sorted quadruples counted\n";
}
