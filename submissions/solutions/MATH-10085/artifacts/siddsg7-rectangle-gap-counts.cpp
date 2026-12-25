// Count exact clusters in the near-square irrational rectangles from the note.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

int main() {
    constexpr std::array<unsigned, 6> cutoffs{100, 1000, 10000, 100000, 1000000, 10000000};
    const unsigned bound = cutoffs.back();
    std::vector<int> enumerated(bound + 1, 0);
    std::vector<int> divisor_sum(bound + 1, 0);
    std::vector<bool> square(bound + 1, false);

    for (unsigned m = 1; m * m <= bound; ++m) {
        square[m * m] = true;
        for (unsigned n = 1; m * m + n * n <= bound; ++n) ++enumerated[m * m + n * n];
    }
    for (unsigned divisor = 1; divisor <= bound; divisor += 2) {
        const int character = divisor % 4 == 1 ? 1 : -1;
        for (unsigned multiple = divisor; multiple <= bound; multiple += divisor) divisor_sum[multiple] += character;
    }

    unsigned reached = 0;
    std::uint64_t states = 0;
    std::uint64_t clusters = 0;
    int largest_cluster = 0;
    std::cout << "square_cutoff,states,clusters,small_gaps,total_gaps,largest_cluster,"
                 "small_gap_threshold_numerator,small_gap_threshold_denominator\n";
    for (unsigned energy = 1; energy <= bound; ++energy) {
        const int count = divisor_sum[energy] - static_cast<int>(square[energy]);
        if (count != enumerated[energy]) throw std::runtime_error("representation counts disagree");
        states += static_cast<std::uint64_t>(count);
        if (count > 0) ++clusters;
        if (count > largest_cluster) largest_cluster = count;
        if (energy == cutoffs[reached]) {
            std::cout << energy << ',' << states << ',' << clusters << ',' << states - clusters << ','
                      << states - 1 << ',' << largest_cluster << ',' << 1 << ',' << 50u * energy << '\n';
            ++reached;
        }
    }
}
