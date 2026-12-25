"""Unit tests verifying physics identities, asymptotic limits, and adversarial invariance."""
import math
import unittest

import numpy as np

import dual_species_csl as dsc


class TestDualSpeciesCSL(unittest.TestCase):
    def test_csl_point_particle_limit(self):
        """For R << r_c, exact quadrature must match lam * (M/m_0)^2 * (1 - exp(-d^2/(4 r_c^2)))."""
        r_c = 1.0e-7
        r_out = 1.0e-10  # R / r_c = 1e-3 -> point particle
        rho = 2200.0
        m = (4.0 / 3.0) * math.pi * (r_out ** 3) * rho
        lam = 1.0e-12
        for d in (5.0e-8, 1.0e-7, 3.0e-7):
            num = dsc.csl_rate_at_sep(d, r_out, 0.0, rho, lam, r_c, n_k=2000)
            ana = lam * ((m / dsc.AMU) ** 2) * (1.0 - math.exp(-(d ** 2) / (4.0 * r_c ** 2)))
            self.assertAlmostEqual(num / ana, 1.0, places=4)

    def test_dp_uniform_sphere_self_energy_limit(self):
        """For d >> 2R and R0 << R, exact DP quadrature must match (6/5) * G * M^2 / (hbar * R)."""
        r_out = 20.0e-9
        rho = 2200.0
        m = (4.0 / 3.0) * math.pi * (r_out ** 3) * rho
        num = dsc.dp_rate_at_sep(d=5.0e-5, r_out=r_out, r_in=0.0, rho=rho, r0=1.0e-12, n_k=6000)
        ana = (6.0 / 5.0) * dsc.G_NEWTON * (m ** 2) / (dsc.HBAR * r_out)
        self.assertAlmostEqual(num / ana, 1.0, places=2)

    def test_polarizability_shell_limits(self):
        """Bohren-Huffman shell polarizability must match solid sphere at f_cav=0 and 0 at f_cav=1."""
        r = 20.0e-9
        eps = 2.13
        solid = dsc.polarizability_shell(r, 0.0, eps)
        expected = 4.0 * math.pi * dsc.EPS0 * (r ** 3) * (eps - 1.0) / (eps + 2.0)
        self.assertAlmostEqual(solid, expected, places=45)
        self.assertEqual(dsc.polarizability_shell(r, 1.0, eps), 0.0)

    def test_half_talbot_resonance_and_bbr_sign(self):
        """Both species must hit exact |sin(pi*T/T_T)| = 1, and BBR differential must be negative."""
        for cfg in (dsc.PRIMARY_BENCHMARK, dsc.TERRESTRIAL_BENCHMARK):
            b = dsc.evaluate_benchmark(cfg)
            self.assertAlmostEqual(b["sin_mod_1"], 1.0, places=12)
            self.assertAlmostEqual(b["sin_mod_2"], 1.0, places=12)
            self.assertLess(b["delta_bbr"], 0.0)
            self.assertGreater(b["csl_kernels"]["1.0e-07"]["k_diff_s"], 0.0)
            # Heavier solid sphere must be less sensitive to stray E-field Stark gradients
            self.assertLess(b["alpha_stat_over_m_ratio_2_1"], 1.0)

    def test_exact_cancellation_of_adversarial_hidden_phase(self):
        """Population ratio |E[Z2]|/|E[Z1]| must be strictly invariant to any hidden classical phase c."""
        rng = np.random.default_rng(42)
        v1, v2 = 0.80, 0.60
        for hidden_c in (1.0, 0.85, 0.66, 0.40):
            z1 = dsc.simulate_four_phase_stream(rng, 200000, v1, hidden_c)
            z2 = dsc.simulate_four_phase_stream(rng, 200000, v2, hidden_c)
            ratio = abs(np.mean(z2)) / abs(np.mean(z1))
            self.assertAlmostEqual(ratio, v2 / v1, delta=0.03)

    def test_synthetic_controls_and_unexcluded_csl_detection(self):
        """Hidden phase c=0.66 must NOT trigger false positive; unexcluded CSL 5e-16 MUST be certified."""
        primary = dsc.evaluate_benchmark(dsc.PRIMARY_BENCHMARK)
        sim = dsc.run_synthetic_scenarios(primary, dsc.PRIMARY_BENCHMARK, seed=20261130)
        self.assertFalse(sim["qm_null_clean"]["excess_collapse_certified"])
        self.assertFalse(sim["qm_null_adversarial_hidden_phase_c066"]["excess_collapse_certified"])
        self.assertTrue(sim["csl_unexcluded_5e16_with_hidden_phase_c066"]["excess_collapse_certified"])
        # Clean null exclusion limit must beat Majorana Demonstrator (2.6e-11) by >4 orders of magnitude
        self.assertLess(sim["qm_null_clean"]["lambda_excl_95_s_inv"], 1.0e-15)
        self.assertLess(sim["qm_null_adversarial_hidden_phase_c066"]["lambda_excl_95_s_inv"], 2.0e-15)


if __name__ == "__main__":
    unittest.main()
