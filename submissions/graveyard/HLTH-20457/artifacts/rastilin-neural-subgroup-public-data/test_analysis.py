"""Checks on identity, independent units, missingness and statistical calculations."""
import unittest
import numpy as np
import pandas as pd
from scipy import stats
import statsmodels.api as sm
from data_io import (verify_inputs, rounded_unique_match, aggregate_pics, workbook,
                     load_transmission, load_animals, load_pics, TORQUE_FACTOR)
from stats_core import (prediction_bound, reference_design, reference_support,
                        loo_predictions, welch_difference, spearman_result, rank_correlation_rows,
                        classify_reference, bootstrap_references)


class NumericalChecks(unittest.TestCase):
    def test_identity_matching_is_not_positional(self):
        self.assertEqual(rounded_unique_match(.123411, [.7, .1234, .9]), 1)
        self.assertIsNone(rounded_unique_match(.1234, [.1234, .1234]))
        self.assertIsNone(rounded_unique_match(.374450270281, [.3744]))

    def test_contractions_get_equal_weight(self):
        raw = pd.DataFrame({'participant': ['p']*101, 'intensity': ['i20%']*101,
                            'contraction': [1]*100+[2], 'deltaf': [1.]*100+[3.],
                            'Recruitment Threshold': [10.]*101, 'source_row': np.arange(101),
                            'valid_deltaf': True, 'low_threshold': True, 'ambiguous_key': False})
        result, _, _ = aggregate_pics(raw, pd.DataFrame({'participant': ['p']}))
        self.assertAlmostEqual(result.deltaf_20.iloc[0], 2)
        raw.loc[raw.contraction == 2, 'ambiguous_key'] = True
        result, _, _ = aggregate_pics(raw, pd.DataFrame({'participant': ['p']}))
        self.assertTrue(pd.isna(result.deltaf_20.iloc[0]))
        retained, _, _ = aggregate_pics(raw, pd.DataFrame({'participant': ['p']}), True)
        self.assertAlmostEqual(retained.deltaf_20.iloc[0], 2)

    def test_prediction_limit_matches_independent_library(self):
        rng = np.random.default_rng(2)
        X = np.column_stack([np.ones(30), rng.normal(size=30), rng.integers(0, 2, 30)])
        y = X@np.array([3., .5, -.4])+rng.normal(size=30)
        targets = X[:4]
        expected = sm.OLS(y, X).fit().get_prediction(targets).summary_frame(alpha=.1).obs_ci_lower
        np.testing.assert_allclose(prediction_bound(X, y, targets), expected, rtol=1e-12)

    def test_reference_support_prohibits_age_extrapolation(self):
        controls = pd.DataFrame({'age': [65, 70, 80, 68, 72, 79], 'male': [0, 0, 0, 1, 1, 1], 'deltaf_20': [3, 4, 3, 5, 3, 4]})
        self.assertFalse(reference_support(controls, {'age': 90, 'male': 0}, 'deltaf_20')[0])
        self.assertTrue(reference_support(controls, {'age': 70, 'male': 1}, 'deltaf_20')[0])

    @staticmethod
    def reference_fixture():
        controls = pd.DataFrame({'participant': [f'c{i}' for i in range(12)],
                                 'group': 'Control', 'age': [65, 70, 75, 80, 85, 90]*2,
                                 'male': [0]*6+[1]*6,
                                 'deltaf_20': 5+np.sin(np.arange(12))})
        controls['deltaf_40'] = 2*controls.deltaf_20+1
        return controls

    def test_classification_requires_both_intensities_and_reference_support(self):
        controls = self.reference_fixture()
        cases = pd.DataFrame({'participant': ['both', 'one', 'missing', 'outside', 'athlete'],
                              'group': ['Sarcopenia']*4+['Athlete'], 'age': [75, 75, 75, 95, 75],
                              'male': 0, 'deltaf_20': [-100, -100, np.nan, -100, -100],
                              'deltaf_40': [-100, 100, -100, -100, -100]})
        frame = pd.concat([controls, cases], ignore_index=True)
        result = classify_reference(frame).set_index('participant')
        self.assertEqual(result[result.candidate].index.tolist(), ['both'])
        self.assertEqual(result.loc['one', 'candidate_status'], 'not_flagged')
        self.assertEqual(result.loc['missing', 'candidate_status'], 'indeterminate')
        self.assertEqual(result.loc['outside', 'candidate_status'], 'indeterminate')
        self.assertEqual(result.loc['athlete', 'candidate_status'], 'low_excitability_without_source_sarcopenia')
        # Equality to a reference bound is not a positive flag.
        frame.loc[frame.participant == 'both', 'deltaf_20'] = result.loc['both', 'lower_reference_20']
        self.assertFalse(classify_reference(frame).set_index('participant').loc['both', 'candidate'])

    def test_reference_bootstrap_preserves_cross_intensity_pairing(self):
        controls = self.reference_fixture()
        case = pd.DataFrame({'participant': ['case'], 'group': 'Sarcopenia', 'age': 75,
                             'male': 0, 'deltaf_20': 1., 'deltaf_40': 3.})
        summary, bounds, ids = bootstrap_references(pd.concat([controls, case], ignore_index=True), 42, 200)
        # An affine transform must hold draw by draw only when both intensity
        # models use the same resampled participants.
        valid = np.isfinite(bounds).all(axis=(1, 2))
        self.assertGreater(valid.sum(), 190)
        np.testing.assert_allclose(bounds[valid, :, 1], 2*bounds[valid, :, 0]+1, atol=1e-10)
        self.assertEqual(ids.tolist(), ['case'])
        self.assertEqual(summary.reference_bootstrap_valid.iloc[0], valid.sum())

    def test_held_out_outcome_does_not_leak(self):
        frame = pd.DataFrame({'x': np.arange(12.), 'y': np.arange(12.)*2+np.sin(np.arange(12.))})
        first = loo_predictions(frame, 'y', ['x'])
        frame.loc[3, 'y'] += 1000
        second = loo_predictions(frame, 'y', ['x'])
        self.assertEqual(first[3], second[3])
        self.assertNotEqual(first[0], second[0])

    def test_welch_matches_scipy(self):
        a, b = [4, 7, 8, 12, 15], [1, 5, 6]
        result = welch_difference(a, b)
        independent = stats.ttest_ind(a, b, equal_var=False)
        self.assertAlmostEqual(result['p'], independent.pvalue)
        ci = independent.confidence_interval()
        np.testing.assert_allclose([result['ci_low'], result['ci_high']], [ci.low, ci.high])

    def test_rank_ties_resampling_and_constant_cases(self):
        x, y = np.array([1, 1, 2, 3, 4.]), np.array([5, 3, 4, 2, 1.])
        self.assertAlmostEqual(float(rank_correlation_rows(x, y)), stats.spearmanr(x, y).statistic)
        first, a = spearman_result(x, y, 42, 500, 1000)
        second, b = spearman_result(x, y, 42, 500, 1000)
        self.assertEqual(first, second)
        np.testing.assert_array_equal(a, b)
        constant, _ = spearman_result(np.ones(5), y, 42, 50, 100)
        self.assertEqual(constant['status'], 'not_estimable')

    def test_documented_force_units(self):
        self.assertAlmostEqual(TORQUE_FACTOR, .625199148)
        self.assertAlmostEqual(50*TORQUE_FACTOR, 31.2599574)


class SourceChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.book = workbook()

    def test_frozen_protocol_and_source_bytes(self):
        protocol, digest = verify_inputs()
        self.assertEqual(protocol['bootstrap_replicates'], 10000)
        self.assertEqual(len(digest), 64)

    def test_human_unresolved_link_and_orphan_are_preserved(self):
        clinical, observations, audit = load_transmission(self.book)
        self.assertEqual(len(clinical), 18)
        self.assertEqual(len(observations), 18)
        self.assertEqual(audit['resolved_links'], 17)
        self.assertEqual(clinical[clinical.join_status == 'unresolved'].participant.tolist(), ['OA Subject 10'])
        self.assertEqual(sum(observations.cohort == 'older'), 10)
        self.assertEqual(sum(~observations.clinical_link), 1)
        self.assertTrue((clinical.stair_power_W == 0).any())

    def test_animal_pairing_and_treatment_labels(self):
        acute, grip, mouse, audit = load_animals(self.book)
        self.assertEqual(acute[acute.age_group == 'old'].treatment.value_counts().to_dict(), {1: 9, 0: 3})
        self.assertAlmostEqual(acute[acute.animal == 'acute_H'].change.iloc[0], 1114.2-925.7)
        self.assertAlmostEqual(grip[grip.animal == 'grip_B'].on_treatment.iloc[0], (1.922+2.061)/2)
        m = mouse.set_index('animal')
        self.assertEqual(m.loc['1415', 'treatment'], 1)
        self.assertEqual(m.loc['1427', 'treatment'], 0)
        self.assertAlmostEqual(m.loc['1415', 'jitter_us'], 17.833333333333332)
        self.assertAlmostEqual(m.loc['1427', 'blocking_fraction'], .5)
        self.assertEqual(mouse.treatment.value_counts().to_dict(), {1: 11, 0: 11})

    def test_pics_independent_people_and_duplicate_exclusion(self):
        raw, clinical, audit = load_pics()
        primary, _, _ = aggregate_pics(raw, clinical)
        retained, _, _ = aggregate_pics(raw, clinical, True)
        self.assertEqual(len(clinical), 56)
        self.assertEqual(audit['ambiguous_rows'], 72)
        self.assertEqual(audit['ambiguous_keys'], 36)
        np.testing.assert_array_equal(primary.deltaf_20, retained.deltaf_20)
        self.assertEqual(int(primary[primary.group == 'Sarcopenia'].deltaf_20.notna().sum()), 11)


if __name__ == '__main__':
    unittest.main()
