// Independent upper-bound check. Enumerates individual matrix entries in order.
// The only relabeling is to sort the eight prescribed diagonal values initially.
#include <array>
#include <iostream>

constexpr int active = 8;
constexpr int columns = 9;
using Row = std::array<int, columns>;
using Residuals = std::array<int, active>;

std::array<Row, active> rows{};
std::array<int, active> diagonal{};
std::array<long long, active + 1> visits{};

void start_row(int i);

void fill_entry(int i, int j, int row_sum, int square_sum, const Residuals& products) {
    if (j == columns) {
        if (row_sum != 0 || square_sum != 0) return;
        for (int h = 0; h < i; ++h)
            if (products[h] != 0) return;
        start_row(i + 1);
        return;
    }

    // The squared norm is at most 34, so an individual entry is at most 5.
    int lower = 0, upper = 5;
    if (j < i) lower = upper = rows[j][i];
    if (j == i) lower = upper = diagonal[i];
    for (int value = lower; value <= upper; ++value) {
        int sum_left = row_sum - value;
        int squares_left = square_sum - value * value;
        int count_left = columns - j - 1;
        if (sum_left < 0 || squares_left < 0) continue;
        if (sum_left * sum_left > count_left * squares_left) continue;
        if (squares_left > sum_left * sum_left) continue;

        Residuals next = products;
        bool feasible = true;
        for (int h = 0; h < i; ++h) {
            next[h] -= value * rows[h][j];
            if (next[h] < 0) feasible = false;
        }
        if (!feasible) continue;
        rows[i][j] = value;
        fill_entry(i, j + 1, sum_left, squares_left, next);
    }
}

void start_row(int i) {
    ++visits[i];
    if (i == active) return;
    Residuals products{};
    for (int h = 0; h < i; ++h) products[h] = 22 - rows[h][i];
    fill_entry(i, 0, 14, 34 - diagonal[i], products);
}

int main() {
    for (int fours = 0; fours <= active; ++fours) {
        for (int twos = 0; twos + fours <= active; ++twos) {
            for (int i = 0; i < active; ++i) {
                if (i < fours) diagonal[i] = 4;
                else if (i < fours + twos) diagonal[i] = 2;
                else diagonal[i] = 0;
            }
            start_row(0);
        }
    }
    for (int i = 0; i <= active; ++i)
        std::cout << i << " completed rows: " << visits[i] << '\n';
    return visits[active] != 0;
}
