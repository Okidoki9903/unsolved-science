"""Source-specific parsing with explicit identities, exclusions and provenance."""
import hashlib
import json
from pathlib import Path

import numpy as np
import openpyxl
import pandas as pd

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'results'
INTENSITIES = ['i20%', 'i40%', 'i60%']
KEY = ['participant', 'intensity', 'contraction', 'mu_id']
TORQUE_FACTOR = (226.8 / (20 * 5 * 5000)) * 1000 * 9.81 * 0.1405


def verify_inputs():
    body = (ROOT / 'protocol.json').read_bytes()
    digest = hashlib.sha256(body).hexdigest()
    if digest != (ROOT / 'protocol.sha256').read_text().strip():
        raise ValueError('Frozen protocol changed')
    manifest = json.loads((ROOT / 'data_manifest.json').read_text())
    for row in manifest['inputs']:
        if 'sha256' in row:
            if hashlib.sha256((ROOT / row['file']).read_bytes()).hexdigest() != row['sha256']:
                raise ValueError(f"Source changed: {row['file']}")
        elif row['required']:
            raise ValueError(f"Required source missing: {row['file']}")
    return json.loads(body), digest


def workbook():
    return openpyxl.load_workbook(ROOT / 'data/jci_data.xlsx', data_only=True)


def rounded_unique_match(value, candidates, decimals=4):
    hits = [i for i, x in enumerate(candidates) if round(float(x), decimals) == round(float(value), decimals)]
    return hits[0] if len(hits) == 1 else None


def load_transmission(w):
    table = w['Table 1']
    records = []
    columns = {'age': 'B', 'sex': 'C', 'height_cm': 'D', 'weight_kg': 'E',
               'bmi': 'F', 'relative_strength_Nm_kg': 'G', 'handgrip_kg': 'H',
               'quadriceps_volume_cm3': 'I', 'appendicular_mass_index': 'J',
               'bodyfat_percent': 'K', 'sppb': 'L', 'stair_power_W': 'M', 'four_square_s': 'N'}
    figure = []
    for r in range(2, w['Figure 1 e'].max_row + 1):
        q = w['Figure 1 e'].cell(r, 1).value
        if not isinstance(q, (int, float)):
            continue
        q2 = w['Figure 1 f'].cell(r, 1).value
        if q != q2:
            raise ValueError('Figure 1 e/f quality columns disagree')
        figure.append({'quality': q, 'jitter_us': w['Figure 1 e'].cell(r, 2).value,
                       'blocking_percent': w['Figure 1 f'].cell(r, 2).value,
                       'figure_row': r})
    groups = []
    for col, group in [('A', 'adult_control'), ('B', 'older_weak'), ('C', 'older_not_weak')]:
        for r in range(2, 11):
            q = w['Figure 1 b'][f'{col}{r}'].value
            if isinstance(q, (int, float)):
                groups.append({'quality': q, 'published_group': group,
                               'jitter_us': w['Figure 1 c'][f'{col}{r}'].value,
                               'blocking_percent': w['figure 1 d '][f'{col}{r}'].value,
                               'group_source': f'Figure 1 b/c/d!{col}{r}'})
    for r in list(range(3, 11)) + list(range(15, 25)):
        rec = {'participant': table[f'A{r}'].value,
               'cohort': 'older' if r >= 15 else 'adult',
               'clinical_source': f'Table 1!A{r}:N{r}'}
        rec.update({name: table[f'{col}{r}'].value for name, col in columns.items()})
        rec['torque_Nm'] = rec['relative_strength_Nm_kg'] * rec['weight_kg']
        rec['quality'] = rec['torque_Nm'] / rec['quadriceps_volume_cm3']
        idx = rounded_unique_match(rec['quality'], [x['quality'] for x in figure])
        gid = rounded_unique_match(rec['quality'], [x['quality'] for x in groups])
        rec['join_status'] = 'unique_quality_match' if idx is not None and gid is not None else 'unresolved'
        if rec['join_status'] == 'unique_quality_match':
            f, g = figure[idx], groups[gid]
            if any(f[k] != g[k] for k in ['jitter_us', 'blocking_percent']):
                raise ValueError('Independent figure representations disagree')
            if (g['published_group'] == 'adult_control') != (rec['cohort'] == 'adult'):
                raise ValueError('Clinical and figure age groups disagree')
            rec.update({k: f[k] for k in ['jitter_us', 'blocking_percent']})
            rec['published_group'] = g['published_group']
            rec['electrophysiology_source'] = f"Figure 1 e/f!A{f['figure_row']}:B{f['figure_row']}; {g['group_source']}"
            rec['quality_rounding_error'] = rec['quality'] - f['quality']
        records.append(rec)
    frame = pd.DataFrame(records)
    if not frame.participant.is_unique or frame.cohort.value_counts().to_dict() != {'older': 10, 'adult': 8}:
        raise ValueError('Unexpected human cohort identities/counts')
    used = {round(x, 4) for x in frame.loc[frame.join_status == 'unique_quality_match', 'quality']}
    orphan = [x for x in figure if round(x['quality'], 4) not in used]
    frame['candidate'] = (frame.published_group == 'older_weak') & (frame.blocking_percent > 0)
    frame['candidate_status'] = np.select(
        [frame.join_status != 'unique_quality_match', frame.candidate,
         (frame.cohort == 'older') & (frame.blocking_percent == 0), frame.cohort == 'older'],
        ['indeterminate', 'weakness_with_observed_transmission_failure',
         'no_blocking_observed', 'blocking_without_published_weakness'], default='adult_comparison')
    audit = {'count': len(frame), 'resolved_links': int((frame.join_status == 'unique_quality_match').sum()),
             'unlinked_figure_records': orphan, 'deposited_old_age_range': [int(frame[frame.cohort == 'older'].age.min()), int(frame[frame.cohort == 'older'].age.max())],
             'prose_age_range': [83, 96], 'zero_stair_power_is_unable_to_perform': True,
             'blocking_denominators': 'Human per-participant synapse denominators not deposited in these sheets; do not reconstruct counts from rounded percentages.'}
    # Figure pairs remain valid observations when a clinical-table identity is
    # unresolved. Never discard measured older data just to force identity joins.
    observations = []
    for f in figure:
        if f['jitter_us'] is None or f['blocking_percent'] is None:
            continue
        gid = rounded_unique_match(f['quality'], [g['quality'] for g in groups])
        if gid is None:
            raise ValueError('Unresolved published figure group')
        g = groups[gid]
        matches = frame[(frame.join_status == 'unique_quality_match') &
                        (frame.quality.round(4) == round(f['quality'], 4))]
        rec = dict(f)
        rec['published_group'] = g['published_group']
        rec['cohort'] = 'adult' if g['published_group'] == 'adult_control' else 'older'
        rec['participant'] = matches.iloc[0].participant if len(matches) == 1 else f"JCI_Figure1_row{f['figure_row']}_unlinked"
        rec['clinical_link'] = len(matches) == 1
        rec['candidate'] = rec['published_group'] == 'older_weak' and rec['blocking_percent'] > 0
        rec['source'] = f"Figure 1 e/f!A{f['figure_row']}:B{f['figure_row']}; {g['group_source']}"
        observations.append(rec)
    observations = pd.DataFrame(observations)
    if observations.cohort.value_counts().to_dict() != {'older': 10, 'adult': 8}:
        raise ValueError('Unexpected complete figure observations')
    return frame, observations, audit


META = {'participant': 'participant', 'group': 'group', 'group_athlete': 'group_athlete',
        'age': 'age', 'sex': 'sex', 'force': 'force', 'body_mass': 'body_mass_kg',
        'height': 'height_m', 'handgrip': 'handgrip_kg', '4m_usual': 'gait_speed_m_s',
        '5sts power_bm': 'sts_power_W_kg', '4_square': 'four_square_s',
        'Right Leg SMM (kg) #1': 'right_leg_mass_kg', 'Left Leg SMM (kg) #1': 'left_leg_mass_kg'}


def load_pics():
    raw = pd.read_excel(ROOT / 'data/pics_data.xlsx', sheet_name='20-40-60', engine='openpyxl')
    raw.columns = raw.columns.str.strip()
    raw = raw.copy()  # Consolidate spreadsheet columns before adding audit fields.
    raw['source_row'] = np.arange(2, len(raw) + 2)
    if raw[KEY].isna().any().any():
        raise ValueError('Missing measurement identity')
    clinical = []
    for pid, group in raw.groupby('participant', sort=True):
        rec = {'source_rows': ';'.join(map(str, group.source_row.tolist()))}
        for field, name in META.items():
            vals = group[field].dropna().unique()
            if len(vals) > 1:
                if not pd.api.types.is_numeric_dtype(group[field]) or not np.allclose(vals, vals[0], rtol=1e-10, atol=1e-10):
                    raise ValueError(f'Conflicting clinical field {field} for {pid}: {vals}')
            rec[name] = vals[0] if len(vals) else np.nan
        clinical.append(rec)
    clinical = pd.DataFrame(clinical).sort_values('participant').reset_index(drop=True)
    if clinical.group.value_counts().to_dict() != {'Control': 23, 'Athlete': 21, 'Sarcopenia': 12}:
        raise ValueError('Unexpected PIC cohort composition')
    if not clinical.sex.isin(['male', 'female']).all():
        raise ValueError('Unknown sex label')
    clinical['male'] = (clinical.sex == 'male').astype(int)
    clinical['torque_Nm'] = clinical.force * TORQUE_FACTOR
    clinical['leg_mass_kg'] = clinical.right_leg_mass_kg + clinical.left_leg_mass_kg
    if (clinical[['torque_Nm', 'leg_mass_kg']] <= 0).any().any():
        raise ValueError('Nonpositive torque or leg mass')
    clinical['log_torque'] = np.log(clinical.torque_Nm)
    clinical['log_leg_mass'] = np.log(clinical.leg_mass_kg)
    raw['ambiguous_key'] = raw.duplicated(KEY, keep=False)
    raw['valid_deltaf'] = np.isfinite(pd.to_numeric(raw.deltaf, errors='coerce'))
    raw['low_threshold'] = pd.to_numeric(raw['Recruitment Threshold'], errors='coerce').between(0, 20)
    raw['primary_eligible'] = ~raw.ambiguous_key & raw.valid_deltaf & raw.low_threshold
    audit = {'people': len(clinical), 'raw_rows': len(raw),
             'ambiguous_keys': int(raw.loc[raw.ambiguous_key, KEY].drop_duplicates().shape[0]),
             'ambiguous_rows': int(raw.ambiguous_key.sum()),
             'ambiguous_participant_intensity': raw.loc[raw.ambiguous_key].groupby(['participant', 'intensity']).size().rename('rows').reset_index().to_dict('records'),
             'torque_factor': TORQUE_FACTOR,
             'muscle_quantity_limit': 'Bioimpedance bilateral leg muscle mass, not tibialis anterior volume.',
             'source_diagnostic_criteria': 'SDOC low grip plus usual gait speed <0.8 m/s; retain deposited group labels.'}
    return raw, clinical, audit


def aggregate_pics(raw, clinical, keep_ambiguous=False):
    valid = raw.valid_deltaf & raw.low_threshold
    if not keep_ambiguous:
        valid &= ~raw.ambiguous_key
    contractions = raw.loc[valid].groupby(['participant', 'intensity', 'contraction']).agg(
        deltaf=('deltaf', 'mean'), recruitment=('Recruitment Threshold', 'mean'),
        unit_records=('deltaf', 'size'), source_rows=('source_row', lambda x: ';'.join(map(str, x))))
    contractions = contractions.reset_index()
    summary = contractions.groupby(['participant', 'intensity']).agg(
        deltaf=('deltaf', 'mean'), recruitment=('recruitment', 'mean'),
        contractions=('contraction', 'size'), unit_records=('unit_records', 'sum')).reset_index()
    summary['eligible'] = summary.contractions >= 2
    result = clinical.copy()
    for intensity, short in zip(INTENSITIES, ['20', '40', '60']):
        piece = summary[summary.intensity == intensity].set_index('participant')
        for field in ['deltaf', 'recruitment', 'contractions', 'unit_records']:
            values = piece[field].copy()
            if field in ['deltaf', 'recruitment']:
                values = values.where(piece.eligible)
            result[f'{field}_{short}'] = result.participant.map(values)
    return result, contractions, summary


def load_animals(w):
    acute = []
    for col in range(2, 17):
        letter = openpyxl.utils.get_column_letter(col)
        age = 'adult' if col < 5 else 'old'
        treatment = 0 if 5 <= col <= 7 else 1
        base = w['Figure 5 e'].cell(4, col).value
        post = w['Figure 5 e'].cell(5, col).value
        acute.append({'animal': f'acute_{letter}', 'age_group': age, 'treatment': treatment,
                      'baseline': base, 'post': post, 'change': post-base,
                      'percent_change': 100*(post/base-1), 'source': f'Figure 5 e!{letter}4:{letter}5'})
    grip = []
    for col in range(2, 11):
        letter = openpyxl.utils.get_column_letter(col)
        rec = {'animal': f'grip_{letter}', 'treatment': int(col < 7), 'source': f'Figure 5 f!{letter}4,{letter}8,{letter}11,{letter}12'}
        for day, row in [(0, 4), (4, 8), (7, 11), (8, 12)]:
            rec[f'day{day}'] = w['Figure 5 f'].cell(row, col).value
        rec['baseline'] = rec['day0']
        rec['on_treatment'] = (rec['day4'] + rec['day7']) / 2
        grip.append(rec)
    # The group label is placed inside each contiguous block of numeric IDs.
    # It is not a forward-fill label and is not encoded by the outcome values.
    sheet = w['Suppl Fig 7 a']
    blocks, current = [], []
    for r in range(5, sheet.max_row + 2):
        if isinstance(sheet.cell(r, 2).value, (int, float)):
            current.append(r)
        elif current:
            labels = [sheet.cell(k, 1).value for k in current if sheet.cell(k, 1).value in ['NMD', 'Vehicle']]
            if len(labels) != 1:
                raise ValueError('Mouse block has no unique treatment label')
            blocks.append((current[0], current[-1], labels[0]))
            current = []
    mouse = []
    for r in range(5, sheet.max_row + 1):
        pid = sheet.cell(r, 2).value
        if not isinstance(pid, (int, float)):
            continue
        labels = [label for first, last, label in blocks if first <= r <= last]
        if len(labels) != 1:
            raise ValueError(f'Ambiguous merged treatment label at mouse row {r}')
        rec = {'animal': str(int(pid)), 'treatment': int(labels[0] == 'NMD'),
               'rx_code': sheet.cell(r, 3).value, 'age_months': sheet.cell(r, 4).value,
               'male': int(sheet.cell(r, 5).value == 2),
               'baseline': sheet.cell(r, 10).value, 'post': sheet.cell(r, 15).value,
               'source_rns': f'Suppl Fig 7 a!B{r}:O{r}'}
        for name, variable, column in [('Suppl Fig 7 b', 'jitter_us', 6), ('Suppl Fig 7 c', 'blocking_fraction', 8)]:
            s = w[name]
            hits = [k for k in range(2, s.max_row+1) if s.cell(k, 2).value == pid]
            if len(hits) != 1:
                raise ValueError('Mouse ID not unique across outcome sheets')
            k = hits[0]
            if s.cell(k, 3).value != rec['rx_code']:
                raise ValueError('Mouse treatment codes disagree')
            rec[variable] = s.cell(k, column).value
            rec[f'source_{variable}'] = f'{name}!B{k}:H{k}'
        mouse.append(rec)
    acute, grip, mouse = map(pd.DataFrame, [acute, grip, mouse])
    if len(acute) != 15 or len(grip) != 9 or len(mouse) != 22:
        raise ValueError('Unexpected animal sample sizes')
    if mouse.treatment.value_counts().to_dict() != {0: 11, 1: 11}:
        raise ValueError('Unexpected mouse treatment groups')
    return acute, grip, mouse, {'mouse_treatment_label_blocks': blocks,
        'rat_allocation': 'Random allocation not established by available rat methods; grip assessors were blinded.',
        'mouse_allocation': 'Random assignment reported in supplement.',
        'mouse_jitter_exclusion': 'Supplement reports one drug-group jitter outlier excluded before the published analysis using ROUT (Q=10%). This locked reanalysis retains all 11 deposited treated animals; its supporting jitter comparison is not an exact replication of that exclusion-based analysis.',
        'dose_discrepancy': 'Grip workbook says 120 mg/kg BID; main paper methods say 60 mg/kg twice daily. Preserve discrepancy, do not resolve by guessing.',
        'rat_identity_limit': 'Column IDs identify animals within each experiment only. No verified cross-experiment linkage.'}
