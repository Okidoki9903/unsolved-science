#!/usr/bin/env python3
"""Check the certificate report using an independently aligned numeric panel."""
import json
from pathlib import Path
import sys

import numpy as np
import pandas as pd


def main():
    source = pd.read_stata(sys.argv[1], convert_categoricals=False)
    report = json.loads(Path(sys.argv[2]).read_text())
    lag = source[["iso", "year", "rconsbarro", "cpi"]].copy()
    lag["year"] += 1
    panel = source.merge(lag, on=["iso", "year"], suffixes=("", "_lag"), validate="1:1")
    panel["growth"] = panel.rconsbarro / panel.rconsbarro_lag
    panel["equity"] = (1 + panel.eq_tr) / (panel.cpi / panel.cpi_lag)
    panel["bill"] = (1 + panel.bill_rate) / (panel.cpi / panel.cpi_lag)
    panel = panel.dropna(subset=["growth", "equity", "bill"]).copy()
    panel["excess"] = panel.equity - panel.bill
    count = 0
    for window, countries in report["windows"].items():
        low, high = (1870, 2020) if window == "all-available" else map(
            int, window.removeprefix("US-").split("-")
        )
        years = panel[panel.year.between(low, high)]
        if window.startswith("US-"):
            years = years[years.iso == "USA"]
        available = years.groupby("iso").size()
        assert set(countries) == set(available[available >= 10].index)
        for iso, expected in countries.items():
            country = years[years.iso == iso]
            assert (len(country), country.year.min(), country.year.max()) == (
                expected["n"], expected["first_year"], expected["last_year"]
            )
            aggregated = country.groupby("growth")[["excess", "bill"]].sum()
            prefixes = aggregated.cumsum()
            residual = prefixes.excess / prefixes.bill
            np.testing.assert_allclose(
                [country.excess.mean(), residual.min(), residual.max()],
                [expected["mean_excess"], expected["bill_scaled_lower"],
                 expected["bill_scaled_upper"]], rtol=1e-9, atol=1e-9,
            )
            for gamma, target in expected["bill_scaled_crra_residual"].items():
                weights = np.power(country.growth / country.growth.min(), -int(gamma))
                answer = np.dot(weights, country.excess) / np.dot(weights, country.bill)
                assert abs(answer - target) < 1e-9
            if "opposite_sign_bracket" in expected:
                left, right = expected["opposite_sign_bracket"]
                for gamma, sign in [(left, 1), (right, -1)]:
                    value = np.dot(np.power(country.growth / country.growth.min(), -gamma),
                                   country.excess)
                    assert sign * value > 1e-6
            if expected.get("positive_at_every_nonnegative_gamma"):
                for gamma in np.linspace(0, 500, 2001):
                    value = np.dot(np.power(country.growth / country.growth.min(), -gamma),
                                   country.excess)
                    assert value > 0
            count += 1
    print(f"independent annual panel confirmed {count} country-window cells")


if __name__ == "__main__":
    main()
