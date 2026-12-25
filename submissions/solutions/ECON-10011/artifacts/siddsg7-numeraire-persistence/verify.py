"""Decompose real-rate persistence on the balanced JST R.6 panel."""

import argparse
import csv
import hashlib
import itertools
import io
import json
from decimal import Decimal
from pathlib import Path
from zipfile import ZipFile

import numpy as np
import pandas as pd

CONVERSION = {'BEL': 40.3399, 'DEU': 1.95583, 'ESP': 166.386, 'FIN': 5.94573,
              'FRA': 6.55957, 'IRL': .787564, 'ITA': 1936.27, 'NLD': 2.20371, 'PRT': 200.482}
EURO = frozenset(CONVERSION)
WINDOWS = ((1950, 1972), (1973, 1998), (1999, 2019), (1999, 2020), (1973, 2020))


def center_time(x):
    return x - x.mean(axis=0)


def summarize(xx, prices, nominal, changes, years):
    denominator = np.sum(xx**2)
    price = np.sum(xx * prices) / denominator
    fx = -np.sum(xx * nominal) / denominator
    slope = 1 + price + fx
    assert np.isclose(slope, np.sum(xx*(xx+prices-nominal))/denominator, atol=1e-13)
    half_life = np.log(.5)/np.log(slope) if 0 < slope < 1 else None
    return {'ar1': float(slope), 'half_life_years_if_0_less_than_beta_less_than_1': float(half_life) if half_life is not None else None,
            'price_contribution_to_beta_minus_one': float(price),
            'nominal_contribution_to_beta_minus_one': float(fx),
            'annual_change_sd_pooled_log_points': float(100*np.sqrt(np.sum(changes**2)/(changes.shape[1]*(years-1)))),
            'lag_sum_squares': float(denominator)}


def one_window(logp, loge, countries):
    q = logp - loge
    lag = center_time(q[:-1])
    dp = center_time(np.diff(logp, axis=0))
    de = center_time(np.diff(loge, axis=0))
    end = center_time(q[1:])
    years, n = lag.shape
    assert np.allclose(end-lag, dp-de, rtol=1e-12, atol=1e-12)
    left, right = np.array(list(itertools.combinations(range(n), 2))).T

    def bilateral(x):
        return x[:, left] - x[:, right]

    cross = [bilateral(x) for x in (lag, dp, de, dp-de)]
    all_pairs = summarize(*cross, years)

    def basket_center(x):
        return x - x.mean(axis=1, keepdims=True)

    centered = [basket_center(x) for x in (lag, dp, de, dp-de)]
    equal_basket = summarize(*centered, years)
    assert abs(all_pairs['lag_sum_squares'] - n*equal_basket['lag_sum_squares']) < 1e-10
    for name in ('ar1', 'price_contribution_to_beta_minus_one', 'nominal_contribution_to_beta_minus_one'):
        assert abs(all_pairs[name] - equal_basket[name]) < 1e-12

    reference = {}
    for i, name in enumerate(countries):
        observed = [x - x[:, i:i+1] for x in (lag, dp, de, dp-de)]
        keep = np.arange(n) != i
        direct = summarize(*(x[:, keep] for x in observed), years)
        # The zero reference series contributes no sum of squares. Stack its
        # centered reference exposure n times to verify each moment identity.
        implied = [np.column_stack((x, np.repeat(x[:, i:i+1], n, axis=1))) for x in centered]
        control = summarize(*implied, years)
        for key in ('ar1', 'price_contribution_to_beta_minus_one', 'nominal_contribution_to_beta_minus_one', 'lag_sum_squares'):
            assert abs(direct[key] - control[key]) < 1e-10
        reference[name] = direct

    euro_pair = np.array([countries[i] in EURO and countries[j] in EURO for i, j in zip(left, right)])
    ireland_pair = np.array([countries[i] == 'IRL' or countries[j] == 'IRL' for i, j in zip(left, right)])
    grouped = {
        label: {'pairs': int(mask.sum()), **summarize(*(x[:, mask] for x in cross), years)}
        for label, mask in (('both_future_or_current_euro', euro_pair), ('other_pairs', ~euro_pair),
                            ('euro_involving_ireland', euro_pair & ireland_pair),
                            ('euro_without_ireland', euro_pair & ~ireland_pair))
    }
    pair_results = {}
    for i, (a, b) in enumerate(zip(left, right)):
        pair = f'{countries[a]}/{countries[b]}'
        direct = summarize(*(x[:, i:i+1] for x in cross), years)
        # Independent regression with an intercept on the raw pair levels.
        level = q[:, a] - q[:, b]
        slope = np.linalg.lstsq(np.column_stack((np.ones(years), level[:-1])), level[1:], rcond=None)[0][1]
        assert abs(direct['ar1'] - slope) < 1e-10
        if euro_pair[i] and ireland_pair[i]:
            pair_results[pair] = direct
    return {'countries': n, 'pairs': len(left), 'transitions_per_pair': years,
            'all_bilateral_pairs': all_pairs, 'all_country_references': reference,
            'euro_groups': grouped, 'individual_ireland_euro_pairs': pair_results}


def ecb_summary(archive):
    daily = {year: [] for year in range(1999, 2021)}
    with ZipFile(archive) as zipped, zipped.open('eurofxref-hist.csv') as source:
        for row in csv.DictReader(io.TextIOWrapper(source, encoding='utf-8')):
            date = row['Date']
            year = int(date[:4])
            if year in daily:
                daily[year].append((date, Decimal(row['USD'])))
    result = []
    for year, observations in daily.items():
        date, last = max(observations)
        count = len(observations)
        mean = sum(value for _, value in observations)/count
        result.append({'year': str(year), 'count': str(count), 'last_date': date,
                       'usd_per_eur_mean': str(mean), 'usd_per_eur_last': str(last)})
    return result


def audit_timing(e, ecb):
    years = [int(row['year']) for row in ecb]
    data = e.loc[years]
    average = np.array([float(row['usd_per_eur_mean']) for row in ecb])
    last = np.array([float(row['usd_per_eur_last']) for row in ecb])
    fits = {}
    for iso, factor in CONVERSION.items():
        normalized = data[iso].to_numpy()/factor
        fits[iso] = {
            name: float(np.max(np.abs(100*np.log(normalized*series))))
            for name, series in (('maximum_error_log_points_vs_inverse_annual_mean', average),
                                 ('maximum_error_log_points_vs_inverse_last_daily_observation', last))
        }
    for iso, fit in fits.items():
        if iso == 'IRL':
            assert fit['maximum_error_log_points_vs_inverse_annual_mean'] < .00006
        else:
            assert fit['maximum_error_log_points_vs_inverse_last_daily_observation'] < 2e-12
    gap = 100*np.log((data['IRL']/CONVERSION['IRL'])/(data['DEU']/CONVERSION['DEU']))
    result = e.copy()
    result.loc[years, 'IRL'] = CONVERSION['IRL']/last
    audit = {'conversion_rates_local_units_per_euro': CONVERSION, 'country_fits_1999_2020': fits,
             'ireland_vs_germany_nominal_log_gap_by_year': {str(k): float(v) for k, v in gap.items()},
             'largest_absolute_gap_year': int(gap.abs().idxmax()),
             'largest_absolute_annual_change_year': int(gap.diff().abs().idxmax()),
             'largest_absolute_annual_change_log_points': float(gap.diff().abs().max())}
    return result, audit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('jst_dta', type=Path)
    parser.add_argument('--ecb-zip', type=Path, help='check the archived annual summaries against the official ECB daily zip')
    args = parser.parse_args()
    with args.jst_dta.open('rb') as source:
        digest = hashlib.file_digest(source, 'sha256').hexdigest()
    assert digest == 'b0ebb74a8d1b5b1bc9033fc46a6dcc578736afff8ce1e1086b7840f2649e79b3'
    with Path(__file__).with_name('ecb_annual.csv').open() as source:
        ecb = list(csv.DictReader(source))
    if args.ecb_zip:
        assert ecb_summary(args.ecb_zip) == ecb
    raw = pd.read_stata(args.jst_dta, columns=['iso', 'year', 'cpi', 'xrusd'])
    p = raw.pivot(index='year', columns='iso', values='cpi')
    e = raw.pivot(index='year', columns='iso', values='xrusd')
    assert tuple(p.columns) == tuple(e.columns)
    countries = list(p.columns)
    harmonized, timing = audit_timing(e, ecb)
    out = {}
    for lo, hi in WINDOWS:
        idx = list(range(lo, hi+1))
        pv, ev = (x.loc[idx].to_numpy() for x in (p, e))
        assert np.all(np.isfinite(pv*ev)) and np.all(pv > 0) and np.all(ev > 0)
        out[f'{lo}-{hi}'] = {'as_delivered': one_window(np.log(pv), np.log(ev), countries)}
        if lo == 1999:
            counterfactual = one_window(np.log(pv), np.log(harmonized.loc[idx].to_numpy()), countries)
            assert abs(counterfactual['euro_groups']['both_future_or_current_euro']['nominal_contribution_to_beta_minus_one']) < 1e-12
            out[f'{lo}-{hi}']['irish_series_harmonized_to_year_end'] = counterfactual
    print(json.dumps({'source_sha256': digest, 'ecb_timing_check': timing, 'windows': out}, indent=2))


if __name__ == '__main__':
    main()
