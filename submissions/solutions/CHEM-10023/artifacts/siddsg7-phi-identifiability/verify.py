"""Exact eight-site countermodels for direct phi-coupling identification."""

import json
from fractions import Fraction as F
from itertools import product

# Integer tenths of a percentage point, from Xu et al.'s reported 5f weights.
METAL_WEIGHT = {'Th': 459, 'Pa': 600, 'U': 689, 'Np': 747, 'Pu': 789, 'Am': 920}


def apply(matrix, vector):
    return [sum(a * b for a, b in zip(row, vector)) for row in matrix]


def example(weight, hopping):
    ligand_weight = 1 - weight
    populations = [weight/2] * 2 + [ligand_weight/6] * 6
    # If H is written in the orthonormal site basis and D is diagonal
    # with the occupied orbital's signed amplitudes, this is D^-1 H D.
    # We can audit H exactly using this rational representation.
    transformed = [[F(0) for _ in range(8)] for _ in range(8)]
    for metal in (0, 1):
        transformed[metal][metal] = ligand_weight + hopping
        transformed[metal][1-metal] = -hopping
        for site in range(2, 8):
            transformed[metal][site] = -ligand_weight/6
            transformed[site][metal] = -weight/2
            transformed[site][site] = weight
    for i, j in product(range(8), repeat=2):
        assert populations[i] * transformed[i][j] == populations[j] * transformed[j][i]

    occupied = [F(1)] * 8
    even_excited = [-ligand_weight] * 2 + [weight] * 6
    odd_metal = [F(1), F(-1)] + [F(0)] * 6
    eigenvalue_odd = ligand_weight + 2*hopping
    assert eigenvalue_odd > 0
    assert apply(transformed, occupied) == [0] * 8
    assert apply(transformed, even_excited) == even_excited
    assert apply(transformed, odd_metal) == [eigenvalue_odd * x for x in odd_metal]
    for site in range(3, 8):
        ring_only = [F(0)] * 8
        ring_only[2], ring_only[site] = -1, 1
        assert apply(transformed, ring_only) == [weight * x for x in ring_only]

    # Rotation in this transformed frame is minus the six-cycle on the ring
    # and minus identity on the two axial phi orbitals. Reflection swaps metals.
    for perm in ([0, 1, 3, 4, 5, 6, 7, 2], [1, 0, 2, 3, 4, 5, 6, 7]):
        for i, j in product(range(8), repeat=2):
            assert transformed[i][j] == transformed[perm[i]][perm[j]]
    assert sum(populations) == 1
    return {
        'direct_hopping_t_per_even_gap': str(hopping),
        'odd_metal_level_per_even_gap': str(eigenvalue_odd),
        'two_electron_direct_energy_per_even_gap': str(-2*hopping*weight),
        'two_electron_metal_offdiagonal_density': str(weight),
        'two_electron_metal_population': str(2*weight),
        'same_symmetry_fragment_orbital_lowering_per_even_gap': str(min(weight, ligand_weight)),
    }


def main():
    controls = {}
    for metal, nominal_weight in METAL_WEIGHT.items():
        weight = F(nominal_weight, 1000)
        overlap_models = [example(weight, hopping) for hopping in (-(1-weight)/4, F(0), F(1, 4))]
        controls[metal] = {'published_5f_weight': str(weight), 'model_controls': overlap_models}
    # The reported percent and magnitude rounded to one decimal represent
    # a separate U2-versus-H8 interfragment orbital interaction term.
    low = F(106575, 100) * F(3245, 10000)
    high = F(106585, 100) * F(3255, 10000)
    lz_alias = [(m, spin) for m, spin in product(range(-3, 4), (-1, 1)) if (2*m+spin-5) % 12 == 0]
    assert lz_alias == [(-3, -1), (2, 1), (3, -1)]
    print(json.dumps({
        'reported_interfragment_phi_stabilization_magnitude_kcal_mol_from_rounding': [float(low), float(high)],
        'reported_uranium_phi_EBO': 0.76,
        'reported_uranium_two_center_AdNDP_occupation': 1.37,
        'C6_spinor_sector_2Omega_mod_12_equals_5_m_and_twice_spin': lz_alias,
        'same_even_spectrum_and_ground_density_controls': controls,
    }, indent=2))


if __name__ == '__main__':
    main()
