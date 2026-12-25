"""Small, independently testable statistical operations for the locked analyses."""
import numpy as np
import pandas as pd
from scipy import stats
import statsmodels.api as sm


def percentile_interval(samples):
    values = np.asarray(samples, float)
    values = values[np.isfinite(values)]
    if not len(values):
        return [np.nan, np.nan]
    return np.quantile(values, [.025, .975]).tolist()


def rank_correlation_rows(x, y):
    rx, ry = stats.rankdata(x, axis=-1), stats.rankdata(y, axis=-1)
    rx -= rx.mean(axis=-1, keepdims=True)
    ry -= ry.mean(axis=-1, keepdims=True)
    denominator = np.sqrt((rx**2).sum(axis=-1) * (ry**2).sum(axis=-1))
    return np.divide((rx*ry).sum(axis=-1), denominator,
                     out=np.full_like(denominator, np.nan, dtype=float), where=denominator > 0)


def spearman_result(x, y, seed, bootstrap=10000, permutations=99999):
    x, y = np.asarray(x, float), np.asarray(y, float)
    keep = np.isfinite(x) & np.isfinite(y)
    x, y = x[keep], y[keep]
    if len(x) < 3 or np.ptp(x) == 0 or np.ptp(y) == 0:
        return {'n': len(x), 'estimate': np.nan, 'ci_low': np.nan, 'ci_high': np.nan,
                'p': np.nan, 'status': 'not_estimable'}, np.array([])
    rho = float(rank_correlation_rows(x, y))
    rng = np.random.default_rng(seed)
    draws = rng.integers(0, len(x), size=(bootstrap, len(x)))
    samples = rank_correlation_rows(x[draws], y[draws])
    # Permuting pre-ranked y is equivalent to ranking each permutation, including ties.
    rx, ry = stats.rankdata(x), stats.rankdata(y)
    rx -= rx.mean(); ry -= ry.mean()
    null = np.empty(permutations)
    denominator = np.linalg.norm(rx)*np.linalg.norm(ry)
    for start in range(0, permutations, 10000):
        n = min(10000, permutations-start)
        perm = rng.permuted(np.broadcast_to(ry, (n, len(ry))), axis=1)
        null[start:start+n] = perm @ rx / denominator
    p = (1 + np.count_nonzero(np.abs(null) >= abs(rho)-1e-12)) / (permutations+1)
    low, high = percentile_interval(samples)
    return {'n': len(x), 'estimate': rho, 'ci_low': low, 'ci_high': high,
            'p': float(p), 'valid_bootstrap': int(np.isfinite(samples).sum()),
            'status': 'estimated'}, samples


def fit_ols(frame, outcome, covariates, term):
    data = frame.dropna(subset=[outcome]+covariates).copy()
    X = sm.add_constant(data[covariates].astype(float), has_constant='add')
    if len(data) <= len(X.columns) or np.linalg.matrix_rank(X) != len(X.columns):
        return {'n': len(data), 'estimate': np.nan, 'ci_low': np.nan, 'ci_high': np.nan,
                'p': np.nan, 'status': 'not_estimable'}, None, data
    model = sm.OLS(data[outcome].astype(float), X).fit(cov_type='HC3', use_t=True)
    ci = model.conf_int().loc[term]
    result = {'n': len(data), 'estimate': float(model.params[term]),
              'ci_low': float(ci.iloc[0]), 'ci_high': float(ci.iloc[1]),
              'p': float(model.pvalues[term]), 'se': float(model.bse[term]),
              'df': float(model.df_resid), 'r_squared': float(model.rsquared), 'status': 'estimated'}
    return result, model, data


def loo_predictions(frame, outcome, covariates):
    if frame[[outcome]+covariates].isna().any().any():
        raise ValueError('LOO must receive the common complete sample')
    X = np.column_stack([np.ones(len(frame)), frame[covariates].to_numpy(float)])
    y = frame[outcome].to_numpy(float)
    predictions = np.full(len(frame), np.nan)
    for i in range(len(frame)):
        train = np.arange(len(frame)) != i
        if np.linalg.matrix_rank(X[train]) != X.shape[1]:
            continue
        predictions[i] = X[i] @ np.linalg.lstsq(X[train], y[train], rcond=None)[0]
    return predictions


def prediction_bound(X, y, targets):
    """One-sided 95% lower *individual prediction* bound, not a mean CI."""
    X, y, targets = map(lambda a: np.asarray(a, float), [X, y, targets])
    if len(y) <= X.shape[1] or np.linalg.matrix_rank(X) != X.shape[1]:
        return np.full(len(targets), np.nan)
    coefficients = np.linalg.lstsq(X, y, rcond=None)[0]
    residual_variance = np.sum((y-X@coefficients)**2)/(len(y)-X.shape[1])
    inverse = np.linalg.inv(X.T@X)
    leverage = np.einsum('ij,jk,ik->i', targets, inverse, targets)
    uncertainty = np.sqrt(residual_variance*(1+leverage))
    return targets@coefficients - stats.t.ppf(.95, len(y)-X.shape[1])*uncertainty


def reference_design(frame):
    return np.column_stack([np.ones(len(frame)), frame.age.to_numpy(float), frame.male.to_numpy(float)])


def reference_support(controls, person, metric):
    ref = controls.dropna(subset=[metric, 'age', 'male'])
    same = ref[ref.male == person['male']]
    if same.empty:
        return False, 'no_same_sex_reference'
    if not same.age.min() <= person['age'] <= same.age.max():
        return False, 'outside_same_sex_reference_age_range'
    if np.linalg.matrix_rank(reference_design(ref)) != 3 or len(ref) <= 3:
        return False, 'reference_not_estimable'
    return True, 'within_reference_support'


def classify_reference(frame):
    result = frame.copy()
    controls = frame[frame.group == 'Control']
    for intensity in ['20', '40']:
        metric = f'deltaf_{intensity}'
        bounds, statuses = [], []
        for _, person in frame.iterrows():
            reference = controls[controls.participant != person.participant] if person.group == 'Control' else controls
            ok, status = reference_support(reference, person, metric)
            if not np.isfinite(person[metric]):
                ok, status = False, 'fewer_than_two_valid_contractions'
            ref = reference.dropna(subset=[metric, 'age', 'male'])
            bound = prediction_bound(reference_design(ref), ref[metric], [[1, person.age, person.male]])[0] if ok else np.nan
            bounds.append(bound); statuses.append(status)
        result[f'lower_reference_{intensity}'] = bounds
        result[f'reference_status_{intensity}'] = statuses
        result[f'below_reference_{intensity}'] = result[metric] < result[f'lower_reference_{intensity}']
    result['classifiable'] = result[['lower_reference_20', 'lower_reference_40']].notna().all(axis=1)
    result['low_both'] = result.classifiable & result.below_reference_20 & result.below_reference_40
    result['candidate'] = (result.group == 'Sarcopenia') & result.low_both
    result['candidate_status'] = np.select(
        [~result.classifiable, result.candidate, result.low_both],
        ['indeterminate', 'candidate_low_excitability', 'low_excitability_without_source_sarcopenia'],
        default='not_flagged')
    return result


def bootstrap_references(frame, seed, replicates=10000):
    controls = frame[frame.group == 'Control'].reset_index(drop=True)
    cases = frame[frame.group == 'Sarcopenia'].reset_index(drop=True)
    targets = reference_design(cases)
    X = reference_design(controls)
    y = controls[['deltaf_20', 'deltaf_40']].to_numpy(float)
    rng = np.random.default_rng(seed)
    strata = [np.flatnonzero(controls.male.to_numpy() == sex) for sex in [0, 1]]
    draws = np.concatenate([rng.choice(ids, size=(replicates, len(ids)), replace=True) for ids in strata], axis=1)
    bounds = np.full((replicates, len(cases), 2), np.nan)
    for b, idx in enumerate(draws):
        for k in range(2):
            valid = np.isfinite(y[idx, k])
            bounds[b, :, k] = prediction_bound(X[idx][valid], y[idx, k][valid], targets)
    summary = []
    for i, person in cases.iterrows():
        support = all(reference_support(controls, person, f'deltaf_{k}')[0] for k in ['20', '40'])
        support &= np.isfinite(person[['deltaf_20', 'deltaf_40']].to_numpy(float)).all()
        valid = np.isfinite(bounds[:, i]).all(axis=1)
        low = (person[['deltaf_20', 'deltaf_40']].to_numpy(float)[None, :] < bounds[:, i]).all(axis=1)
        rec = {'participant': person.participant, 'reference_bootstrap_valid': int(valid.sum()),
               'reference_low_both_fraction': float(low[valid].mean()) if support and valid.any() else np.nan}
        for k, label in enumerate(['20', '40']):
            interval = percentile_interval(bounds[:, i, k]) if support else [np.nan, np.nan]
            rec[f'lower_reference_{label}_ci_low'], rec[f'lower_reference_{label}_ci_high'] = interval
        summary.append(rec)
    return pd.DataFrame(summary), bounds, cases.participant.to_numpy(str)


def welch_difference(treated, control):
    treated, control = np.asarray(treated, float), np.asarray(control, float)
    treated, control = treated[np.isfinite(treated)], control[np.isfinite(control)]
    v1, v0 = treated.var(ddof=1)/len(treated), control.var(ddof=1)/len(control)
    se = np.sqrt(v1+v0)
    df = (v1+v0)**2/(v1**2/(len(treated)-1)+v0**2/(len(control)-1))
    difference = treated.mean()-control.mean()
    interval = difference + np.array([-1, 1])*stats.t.ppf(.975, df)*se
    return {'n': len(treated)+len(control), 'n_treated': len(treated), 'n_control': len(control),
            'estimate': float(difference), 'ci_low': float(interval[0]), 'ci_high': float(interval[1]),
            'p': float(2*stats.t.sf(abs(difference/se), df)), 'df': float(df),
            'treated_mean': float(treated.mean()), 'control_mean': float(control.mean()), 'status': 'estimated'}
