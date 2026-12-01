// Print inclusion-maximal union-independent families on four or five points.
// Bit t in a family mask represents the nonempty point set with mask t.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>

using Mask = std::uint32_t;
std::array<std::array<Mask, 5>, 32> smaller{};
int points, limit;

bool has_private_point(int set, Mask family) {
    for (int i = 0; i < points; ++i)
        if ((set & (1 << i)) && !(family & smaller[set][i])) return true;
    return false;
}

bool can_insert(int set, Mask family) {
    family |= Mask(1) << set;
    for (Mask rest = family; rest; rest &= rest - 1)
        if (!has_private_point(std::countr_zero(rest), family)) return false;
    return true;
}

void enumerate(int set, Mask family) {
    if (set == limit) {
        for (int t = 1; t < limit; ++t)
            if (!(family & (Mask(1) << t)) && can_insert(t, family)) return;
        std::cout << family << '\n';
        return;
    }
    enumerate(set + 1, family);
    // Strict supersets have larger numeric masks, so only this new member can fail.
    if (has_private_point(set, family)) enumerate(set + 1, family | (Mask(1) << set));
}

int main(int argc, char** argv) {
    if (argc != 2 || (std::string(argv[1]) != "4" && std::string(argv[1]) != "5")) return 1;
    points = std::stoi(argv[1]);
    limit = 1 << points;
    for (int set = 1; set < limit; ++set)
        for (int t = 1; t < set; ++t)
            if ((t & set) == t)
                for (int i = 0; i < points; ++i)
                    if (t & (1 << i)) smaller[set][i] |= Mask(1) << t;
    enumerate(1, 0);
}
