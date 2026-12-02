"""Check the PHYS-20475 audit's arithmetic and synthetic ledger."""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import unittest


def evaluate(constant, coefficients, point):
    return constant + sum(
        coefficient * value
        for coefficient, value in zip(coefficients, point, strict=True)
    )


def affine_minimum(constant, coefficients, bounds):
    endpoints = [
        lower if coefficient >= 0 else upper
        for coefficient, (lower, upper) in zip(coefficients, bounds, strict=True)
    ]
    return evaluate(constant, coefficients, endpoints)


def parse_example(example):
    captured = Fraction(example["captured"])
    source_bounds = tuple(map(Fraction, example["source_capacity"]))
    coefficients, bounds, allocations, capacity_lowers = [], [], [], []
    for route in example["routes"].values():
        allocation = Fraction(route["allocation"])
        allocations.append(allocation)
        capacity_lowers.append(Fraction(route["capacity"][0]))
        coefficients.extend((allocation, -allocation))
        bounds.extend(tuple(map(Fraction, route[field])) for field in ("retention", "emissions"))
    feasible = (
        0 <= captured <= source_bounds[0]
        and sum(allocations) == captured
        and all(0 <= allocation <= lower for allocation, lower in zip(allocations, capacity_lowers, strict=True))
    )
    return feasible, coefficients, bounds


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        script = Path(__file__).resolve()
        submission = script.parents[2] / (script.parent.name + ".json")
        cls.payload = json.loads(submission.read_text(encoding="utf-8"))["payload"]

    def test_literal_storage_ratio(self):
        values = self.payload["source_literal_arithmetic"]
        ratio = Fraction(values["storage_capacity_upper_figure_gt"]) / Fraction(
            values["annual_emissions_order_of_magnitude_gt_per_year"]
        )
        self.assertEqual(ratio, Fraction(1100, 3))
        self.assertEqual(ratio, Fraction(values["literal_capacity_divided_by_annual_emissions_years"]))

    def test_literal_emissions_ratio(self):
        values = self.payload["source_literal_arithmetic"]
        implied = Fraction(values["building_materials_reduction_gt_per_year"]) / Fraction(
            values["building_materials_share_of_global_emissions"]
        )
        self.assertEqual(implied, 32)
        self.assertEqual(implied, Fraction(values["literal_implied_annual_emissions_gt_per_year"]))

    def test_feasibility_uses_lower_capacity_bounds(self):
        example = self.payload["synthetic_example"]
        self.assertTrue(parse_example(example)[0])
        smaller_source = dict(example, source_capacity=["19/10", "5/2"])
        self.assertFalse(parse_example(smaller_source)[0])
        routes = example["routes"]
        smaller_sink = dict(routes["storage"], capacity=["7/5", "2"])
        self.assertFalse(parse_example(dict(example, routes=dict(routes, storage=smaller_sink)))[0])

    def test_total_allocation_must_equal_captured_mass(self):
        example = self.payload["synthetic_example"]
        self.assertFalse(parse_example(dict(example, captured="19/10"))[0])

    def test_endpoint_rule_against_all_sixteen_corners(self):
        example = self.payload["synthetic_example"]
        _, coefficients, bounds = parse_example(example)
        corners = [evaluate(0, coefficients, point) for point in product(*bounds)]
        self.assertEqual(len(corners), 16)
        minimum = affine_minimum(0, coefficients, bounds)
        maximum = -affine_minimum(0, [-value for value in coefficients], bounds)
        self.assertEqual((minimum, maximum), (min(corners), max(corners)))
        self.assertEqual((minimum, maximum), (Fraction(4, 5), Fraction(8, 5)))
        self.assertEqual(minimum, Fraction(example["expected"]["minimum"]))
        self.assertEqual(maximum, Fraction(example["expected"]["maximum"]))

    def test_midpoint_passes_and_worst_case_fails(self):
        example = self.payload["synthetic_example"]
        feasible, coefficients, bounds = parse_example(example)
        midpoint = evaluate(0, coefficients, [(lower + upper) / 2 for lower, upper in bounds])
        minimum = affine_minimum(0, coefficients, bounds)
        target = Fraction(example["target"])
        self.assertTrue(feasible)
        self.assertEqual(midpoint, Fraction(6, 5))
        self.assertEqual(midpoint, Fraction(example["expected"]["midpoint"]))
        self.assertTrue(midpoint >= target)
        self.assertFalse(minimum >= target)
        self.assertEqual(midpoint >= target, example["expected"]["midpoint_pass"])
        self.assertEqual(minimum >= target, example["expected"]["robust_pass"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
