#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

struct Group {
  std::string name;
  int size;
  std::vector<std::vector<int>> table;

  int multiply(int a, int b) const { return table[a][b]; }

  void validate() const {
    for (int a = 0; a < size; ++a) {
      assert(multiply(0, a) == a && multiply(a, 0) == a);
      bool has_inverse = false;
      for (int b = 0; b < size; ++b) {
        assert(0 <= multiply(a, b) && multiply(a, b) < size);
        has_inverse |= multiply(a, b) == 0 && multiply(b, a) == 0;
        for (int c = 0; c < size; ++c)
          assert(multiply(multiply(a, b), c) == multiply(a, multiply(b, c)));
      }
      assert(has_inverse);
    }
  }
};

template<class Operation>
Group make_group(std::string name, int size, Operation multiply) {
  Group group{name, size, std::vector(size, std::vector<int>(size))};
  for (int a = 0; a < size; ++a)
    for (int b = 0; b < size; ++b)
      group.table[a][b] = multiply(a, b);
  group.validate();
  return group;
}

Group abelian(std::string name, std::vector<int> factors) {
  int size = 1;
  for (int factor : factors) size *= factor;
  return make_group(name, size, [factors](int a, int b) {
    int value = 0, place = 1;
    for (auto it = factors.rbegin(); it != factors.rend(); ++it) {
      const int m = *it;
      value += place * ((a % m + b % m) % m);
      place *= m;
      a /= m;
      b /= m;
    }
    return value;
  });
}

Group dihedral(std::string name, int n) {
  return make_group(name, 2*n, [n](int a, int b) {
    return (a/n ^ b/n)*n + (a%n + (a < n ? b%n : n-b%n)) % n;
  });
}

Group quaternion() {
  // Element 2b+s denotes (-1)^s times one of 1, i, j, k.
  constexpr int units[4][4] = {
    {0, 2, 4, 6}, {2, 1, 6, 5}, {4, 7, 1, 2}, {6, 4, 3, 1}};
  return make_group("Q8", 8, [&](int a, int b) {
    return units[a/2][b/2] ^ (a%2) ^ (b%2);
  });
}

struct Search {
  const Group& group;
  std::array<int, 10> owner{};
  std::array<int, 4> products{};
  std::uint64_t leaves = 0;

  // Three bitmasks, for the leader-only, any-identity, and relaxed tie rules.
  std::array<int, 3> solve(unsigned unused, int move, int partial) {
    const int player = move % 3;
    const int round = move / 3;
    if (!unused) {
      ++leaves;
      if (player != 0) products[round] = partial;
      std::array<int, 3> scores{};
      for (int i = 0; i < (move+2)/3; ++i) ++scores[owner[products[i]]];
      int max_score = *std::max_element(scores.begin(), scores.end());
      int leaders = 0;
      for (int p = 0; p < 3; ++p) if (scores[p] == max_score) leaders |= 1<<p;
      if (!(leaders & (leaders-1))) return {leaders, leaders, leaders};
      int identity = 1 << owner[0];
      return {leaders & identity, identity, leaders | identity};
    }
    std::array<int, 3> some{0,0,0}, every{7,7,7};
    for (int x = 0; x < group.size; ++x) {
      if (!(unused & (1u<<x))) continue;
      owner[x] = player;
      int next = group.multiply(partial, x);
      if (player == 2) products[round] = next;
      const auto child = solve(unused ^ (1u<<x), move+1, player == 2 ? 0 : next);
      for (int r = 0; r < 3; ++r) {
        some[r] |= child[r];
        every[r] &= child[r];
      }
    }
    std::array<int, 3> result{};
    for (int r = 0; r < 3; ++r)
      result[r] = (some[r] & (1<<player)) | (every[r] & (7^(1<<player)));
    return result;
  }
};

int main() {
  const std::vector<Group> groups{
      abelian("C1", {1}), abelian("C2", {2}), abelian("C3", {3}),
      abelian("C4", {4}), abelian("C2xC2", {2,2}), abelian("C5", {5}),
      abelian("C6", {6}), dihedral("S3", 3), abelian("C7", {7}),
      abelian("C8", {8}), abelian("C2xC4", {2,4}), abelian("C2xC2xC2", {2,2,2}),
      dihedral("D4", 4), quaternion(), abelian("C9", {9}), abelian("C3xC3", {3,3}),
      abelian("C10", {10}), dihedral("D5", 5)};
  for (const Group& group : groups) {
    Search search{group};
    const auto result = search.solve((1u<<group.size)-1, 0, 0);
    std::uint64_t leaves = 1;
    for (int i = 2; i <= group.size; ++i) leaves *= i;
    assert(search.leaves == leaves);
    std::cout << group.name << ' ' << result[0] << ' ' << result[1]
              << ' ' << result[2] << ' ' << leaves << '\n';
  }
}
