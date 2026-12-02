"""Execute the frozen neural subgroup analyses and export every specified result."""
from datetime import datetime, timezone
import hashlib
import importlib.metadata
import json
from pathlib import Path
import platform

import numpy as np
import pandas as pd
from statsmodels.stats.multitest import multipletests

from data_io import (ROOT, OUT, KEY, verify_inputs, workbook, load_transmission,
                     load_pics, aggregate_pics, load_animals)
from stats_core import (spearman_result, rank_correlation_rows, fit_ols, loo_predictions,
                        classify_reference, bootstrap_references, welch_difference, reference_support)


def save_csv(frame, name):
    frame.to_csv(OUT / name, index=False, float_format='%.12g')


def json_safe(value):
    if isinstance(value, dict):
        return {str(k): json_safe(v) for k, v in value.items()}
    if isinstance(value, (list, tuple, np.ndarray)):
        return [json_safe(v) for v in value]
    if isinstance(value, (np.bool_,)):
        return bool(value)
    if isinstance(value, (np.integer,)):
        return int(value)
    if isinstance(value, (float, np.floating)):
        return float(value) if np.isfinite(value) else None
    return value


def save_json(value, name):
    (OUT / name).write_text(json.dumps(json_safe(value), indent=2, allow_nan=False)+'\n', encoding='utf-8')


def main():
    protocol, digest = verify_inputs()
    OUT.mkdir(exist_ok=True)
    seed, B, P = protocol['seed'], protocol['bootstrap_replicates'], protocol['permutation_replicates']
    print('Validated protocol and source hashes', flush=True)
    w = workbook()
    human, observations, h_audit = load_transmission(w)
    save_csv(human, 'transmission_participants.csv')
    save_csv(observations, 'transmission_observations.csv')
    save_csv(observations[observations.cohort == 'older'], 'transmission_candidates.csv')
    old = observations[observations.cohort == 'older']
    weak = old[old.published_group == 'older_weak']
    linked_old = human[human.cohort == 'older']
    comparisons = [
        ('transmission_primary', old, 'blocking_percent', 'quality', 'human_primary'),
        ('transmission_weak_only', weak, 'blocking_percent', 'quality', 'secondary'),
        ('transmission_jitter', old, 'jitter_us', 'quality', 'secondary'),
        ('transmission_all_ages', observations, 'blocking_percent', 'quality', 'age_contrast_context'),
        ('transmission_sppb', linked_old, 'blocking_percent', 'sppb', 'secondary'),
        ('transmission_stair_power', linked_old, 'blocking_percent', 'stair_power_W', 'secondary'),
        ('transmission_four_square', linked_old, 'blocking_percent', 'four_square_s', 'secondary'),
    ]
    stats_rows, loo_rows, arrays = [], [], {}
    for i, (name, data, x, y, family) in enumerate(comparisons):
        result, samples = spearman_result(data[x], data[y], seed+i, B, P)
        stats_rows.append({'analysis': name, 'family': family, 'method': 'Spearman_participant_permutation',
                           'outcome': y, 'predictor': x, **result})
        arrays[name] = samples
    for i in range(len(old)):
        sample = old.drop(old.index[i])
        loo_rows.append({'analysis': 'transmission_primary', 'omitted': old.iloc[i].participant,
                         'estimate': float(rank_correlation_rows(sample.blocking_percent.to_numpy(), sample.quality.to_numpy()))})
    print('Transmission analysis complete', flush=True)

    raw, clinical, p_audit = load_pics()
    pics, contractions, measurement_summary = aggregate_pics(raw, clinical)
    retained, _, _ = aggregate_pics(raw, clinical, keep_ambiguous=True)
    save_csv(raw[KEY+['source_row', 'deltaf', 'Recruitment Threshold', 'ambiguous_key',
                      'valid_deltaf', 'low_threshold', 'primary_eligible']], 'excitability_measurement_ledger.csv')
    save_csv(contractions, 'excitability_contraction_means.csv')
    save_csv(measurement_summary, 'excitability_measurement_summary.csv')
    candidates = classify_reference(pics)
    reference_summary, reference_arrays, reference_ids = bootstrap_references(pics, seed+100, B)
    candidates = candidates.merge(reference_summary, on='participant', how='left', validate='one_to_one')
    save_csv(candidates, 'excitability_participants.csv')
    columns = ['participant', 'group', 'age', 'sex', 'torque_Nm', 'leg_mass_kg',
               'deltaf_20', 'contractions_20', 'lower_reference_20', 'below_reference_20',
               'deltaf_40', 'contractions_40', 'lower_reference_40', 'below_reference_40',
               'reference_status_20', 'reference_status_40', 'classifiable', 'candidate',
               'candidate_status', 'reference_low_both_fraction', 'reference_bootstrap_valid',
               'lower_reference_20_ci_low', 'lower_reference_20_ci_high',
               'lower_reference_40_ci_low', 'lower_reference_40_ci_high']
    save_csv(candidates[candidates.group == 'Sarcopenia'][columns], 'excitability_candidates.csv')
    arrays['reference_bounds'] = reference_arrays
    arrays['reference_case_ids'] = reference_ids
    sensitivity_columns = [name for name in columns if not name.startswith('reference_low_both_')
                           and not name.startswith('reference_bootstrap_') and '_ci_' not in name]
    save_csv(classify_reference(retained)[sensitivity_columns], 'excitability_duplicate_sensitivity_classification.csv')

    ordinary = pics[pics.group != 'Athlete']
    base = ['age', 'male', 'log_leg_mass']
    controls = pics[pics.group == 'Control']
    # Age-range sensitivity uses the full control range. Leave-one-control-out
    # limits are only for display/classification, not for redefining this range.
    supported = ordinary[[reference_support(controls, row, 'deltaf_20')[0]
                          for _, row in ordinary.iterrows()]]
    models = [
        ('excitability_primary', ordinary, 'log_torque', base+['deltaf_20'], 'deltaf_20', 'human_primary'),
        ('excitability_duplicates_retained', retained[retained.group != 'Athlete'], 'log_torque', base+['deltaf_20'], 'deltaf_20', 'sensitivity'),
        ('excitability_i40', ordinary, 'log_torque', base+['deltaf_40'], 'deltaf_40', 'sensitivity'),
        ('excitability_i60', ordinary, 'log_torque', base+['deltaf_60'], 'deltaf_60', 'secondary'),
        ('excitability_recruitment_adjusted', ordinary, 'log_torque', base+['recruitment_20', 'deltaf_20'], 'deltaf_20', 'sensitivity'),
        ('excitability_age_support', supported, 'log_torque', base+['deltaf_20'], 'deltaf_20', 'sensitivity'),
        ('excitability_cases_only', ordinary[ordinary.group == 'Sarcopenia'], 'log_torque', base+['deltaf_20'], 'deltaf_20', 'secondary'),
        ('excitability_sts_power', ordinary, 'sts_power_W_kg', base+['deltaf_20'], 'deltaf_20', 'secondary_screening_overlap'),
        ('excitability_four_square', ordinary, 'four_square_s', base+['deltaf_20'], 'deltaf_20', 'secondary'),
    ]
    predictions, model_ledger = [], []
    for name, data, outcome, covariates, term, family in models:
        result, model, complete = fit_ols(data, outcome, covariates, term)
        record = {'analysis': name, 'family': family, 'method': 'OLS_HC3_t', 'outcome': outcome,
                  'predictor': term, 'covariates': '+'.join(covariates), **result}
        for _, row in data.iterrows():
            missing = [field for field in [outcome]+covariates if pd.isna(row[field])]
            model_ledger.append({'analysis': name, 'participant': row.participant,
                                 'included': not missing, 'missing': ';'.join(missing)})
        if model is not None and outcome == 'log_torque':
            small = [x for x in covariates if x != term]
            predicted_base = loo_predictions(complete, outcome, small)
            predicted_full = loo_predictions(complete, outcome, covariates)
            y = complete[outcome].to_numpy(float)
            valid = np.isfinite(predicted_base) & np.isfinite(predicted_full)
            record['loo_folds_estimable'] = int(valid.sum())
            if valid.all():
                record['loo_rmse_base'] = float(np.sqrt(np.mean((y-predicted_base)**2)))
                record['loo_rmse_full'] = float(np.sqrt(np.mean((y-predicted_full)**2)))
                record['loo_rmse_change'] = record['loo_rmse_full']-record['loo_rmse_base']
            for j, (_, row) in enumerate(complete.iterrows()):
                predictions.append({'analysis': name, 'participant': row.participant,
                                    'observed_log_torque': y[j], 'predicted_base': predicted_base[j],
                                    'predicted_full': predicted_full[j]})
            if name == 'excitability_primary':
                for idx, row in complete.iterrows():
                    check, _, _ = fit_ols(complete.drop(idx), outcome, covariates, term)
                    loo_rows.append({'analysis': name, 'omitted': row.participant, 'estimate': check['estimate']})
        stats_rows.append(record)
    save_csv(pd.DataFrame(predictions), 'excitability_held_out_predictions.csv')
    save_csv(pd.DataFrame(model_ledger), 'excitability_model_ledger.csv')
    p_audit['eligible_by_group'] = pics.groupby('group')[['deltaf_20', 'deltaf_40', 'deltaf_60']].count().to_dict()
    p_audit['reference_case_bootstrap'] = 'Control resampling frequency is not a posterior probability or independently validated diagnosis.'
    print('Excitability analysis and reference uncertainty complete', flush=True)

    acute, grip, mouse, a_audit = load_animals(w)
    save_csv(acute, 'rat_acute_force.csv'); save_csv(grip, 'rat_grip.csv'); save_csv(mouse, 'mouse_transmission.csv')
    old_rats = acute[acute.age_group == 'old']
    for metric, family in [('change', 'animal_strength_primary'), ('percent_change', 'sensitivity')]:
        name = 'rat_acute_'+metric
        result = welch_difference(old_rats[old_rats.treatment == 1][metric], old_rats[old_rats.treatment == 0][metric])
        stats_rows.append({'analysis': name, 'family': family, 'method': 'Welch_t', 'outcome': metric, **result})
        if metric == 'change':
            for idx, row in old_rats.iterrows():
                sub = old_rats.drop(idx)
                estimate = sub[sub.treatment == 1][metric].mean()-sub[sub.treatment == 0][metric].mean()
                loo_rows.append({'analysis': name, 'omitted': row.animal, 'estimate': float(estimate)})
    for outcome, family in [('on_treatment', 'animal_strength_primary'), ('day8', 'washout'), ('day4', 'secondary'), ('day7', 'secondary')]:
        result, _, _ = fit_ols(grip, outcome, ['baseline', 'treatment'], 'treatment')
        stats_rows.append({'analysis': 'rat_grip_'+outcome, 'family': family,
                           'method': 'ANCOVA_HC3_t', 'outcome': outcome, **result})
        if outcome == 'on_treatment':
            for idx, row in grip.iterrows():
                check, _, _ = fit_ols(grip.drop(idx), outcome, ['baseline', 'treatment'], 'treatment')
                loo_rows.append({'analysis': 'rat_grip_'+outcome, 'omitted': row.animal, 'estimate': check['estimate']})
    for name, covariates in [('mouse_rns_50Hz', ['baseline', 'treatment']),
                              ('mouse_rns_sex_adjusted', ['baseline', 'male', 'treatment'])]:
        result, _, _ = fit_ols(mouse, 'post', covariates, 'treatment')
        stats_rows.append({'analysis': name, 'family': 'mechanistic_support', 'method': 'ANCOVA_HC3_t',
                           'outcome': 'signed_CMAP_percent_change', **result})
    for metric in ['jitter_us', 'blocking_fraction']:
        result = welch_difference(mouse[mouse.treatment == 1][metric], mouse[mouse.treatment == 0][metric])
        stats_rows.append({'analysis': 'mouse_'+metric, 'family': 'mechanistic_support',
                           'method': 'Welch_t', 'outcome': metric, **result})
    results = pd.DataFrame(stats_rows)
    results['p_holm'] = np.nan
    for family in ['human_primary', 'animal_strength_primary']:
        ix = results.index[results.family == family]
        if len(ix) != 2:
            raise ValueError('Multiplicity family must retain both prespecified tests')
        # Preserve a two-test family even if a comparison is unestimable.
        results.loc[ix, 'p_holm'] = multipletests(results.loc[ix, 'p'].fillna(1), method='holm')[1]
    save_csv(results, 'statistical_results.csv')
    save_csv(pd.DataFrame(loo_rows), 'leave_one_out_effects.csv')
    np.savez_compressed(OUT / 'bootstrap_samples.npz', **arrays)
    save_json({'transmission': h_audit, 'excitability': p_audit, 'animals': a_audit,
               'implementation_notes': [
                   'Primary transmission correlation uses all 10 published paired older observations. One has no accepted clinical-table link and keeps a figure-row ID; linked mobility tests use available clinical joins only.',
                   'The source pre-screen included sit-to-stand difficulty; sit-to-stand is a secondary outcome with screening overlap, not independent validation.',
                   'Candidates are exploratory co-occurrence/reference flags, never assigned treatment responsiveness.'
               ]}, 'data_audit.json')
    primary_pic = results.set_index('analysis').loc['excitability_primary']
    conclusions = {
        'transmission_candidate_observations': int(old.candidate.sum()),
        'transmission_candidates_with_clinical_id': int((old.candidate & old.clinical_link).sum()),
        'excitability_candidate_ids': candidates[candidates.candidate].participant.tolist(),
        'excitability_indeterminate_case_ids': candidates[(candidates.group == 'Sarcopenia') & ~candidates.classifiable].participant.tolist(),
        'excitability_incremental_criterion_met': bool(primary_pic.estimate > 0 and primary_pic.p_holm < .05 and primary_pic.get('loo_rmse_change', np.inf) < 0),
        'human_intervention_evidence_generated': False,
    }
    save_json(conclusions, 'conclusions.json')
    packages = ['numpy', 'pandas', 'scipy', 'statsmodels', 'matplotlib', 'openpyxl', 'pypdf']
    save_json({'completed_at_utc': datetime.now(timezone.utc).isoformat(), 'client_date': '2026-12-02',
               'protocol_sha256': digest, 'python': platform.python_version(),
               'packages': {p: importlib.metadata.version(p) for p in packages},
               'code_sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in ROOT.glob('*.py')},
               'seed': seed, 'bootstrap_replicates': B, 'permutation_replicates': P}, 'run_manifest.json')
    from figures import make_figures
    make_figures(observations, candidates, results, acute, grip, mouse)
    print(json.dumps(conclusions), flush=True)
    print(results[results.family.isin(['human_primary', 'animal_strength_primary'])][
        ['analysis', 'n', 'estimate', 'ci_low', 'ci_high', 'p_holm', 'loo_rmse_change']].to_string(index=False), flush=True)


if __name__ == '__main__':
    main()
