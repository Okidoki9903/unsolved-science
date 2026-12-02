"""Standalone scientific figures; all annotations are calculated results."""
import os
from pathlib import Path
ROOT = Path(__file__).resolve().parent
os.environ.setdefault('MPLCONFIGDIR', str(ROOT / '.cache' / 'matplotlib'))
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

COLORS = {'Control': '#3376a3', 'Sarcopenia': '#b4473c', 'Athlete': '#668941'}


def export(fig, name):
    fig.savefig(ROOT / 'results' / f'{name}.png', dpi=180, bbox_inches='tight')
    fig.savefig(ROOT / 'results' / f'{name}.pdf', bbox_inches='tight')
    plt.close(fig)


def result_label(row, units=''):
    return f"Effect {row.estimate:.3g}{units}\n95% CI {row.ci_low:.3g} to {row.ci_high:.3g}"


def make_figures(human, pics, results, acute, grip, mouse):
    plt.rcParams.update({'font.size': 10, 'axes.spines.top': False, 'axes.spines.right': False,
                         'axes.titleweight': 'bold', 'font.family': 'DejaVu Sans'})
    stats = results.set_index('analysis')
    old = human[human.cohort == 'older']
    fig, axes = plt.subplots(1, 2, figsize=(11, 4.3), layout='constrained')
    for group, color, title in [('adult', '#3376a3', 'Younger/middle-aged'), ('older', '#b4473c', 'Older')]:
        d = human[human.cohort == group]
        axes[0].scatter(d.blocking_percent, d.quality, color=color, label=f'{title} (n={len(d)})')
    axes[0].set(title='All ages: comparison context', xlabel='Synapses with blocking (%)', ylabel='Strength per MRI muscle volume (Nm/cm³)')
    axes[0].legend(fontsize=8)
    axes[1].scatter(old.blocking_percent, old.quality, c=['#b4473c' if x else '#777777' for x in old.candidate])
    for _, row in old.iterrows():
        label = row.participant.replace('OA Subject ', 'OA') if row.clinical_link else 'Figure row 11*'
        axes[1].annotate(label, (row.blocking_percent, row.quality), xytext=(4, 5), textcoords='offset points', fontsize=8)
    r = stats.loc['transmission_primary']
    axes[1].set(title=f'Within older adults (n={int(r.n)})', xlabel='Synapses with blocking (%)', ylabel='Strength per MRI muscle volume (Nm/cm³)')
    axes[1].text(.98, .97, f'Spearman r = {r.estimate:.2f}\n95% CI {r.ci_low:.2f} to {r.ci_high:.2f}', transform=axes[1].transAxes, va='top', ha='right', fontsize=9)
    fig.suptitle('Transmission measurements and muscle strength')
    fig.supxlabel('*Figure measurement retained; clinical-table identity fails the locked rounding match.', fontsize=9)
    export(fig, 'transmission')

    fig, axes = plt.subplots(1, 2, figsize=(11, 4.6), layout='constrained')
    cases = pics[pics.group == 'Sarcopenia']
    valid = cases[cases.classifiable]
    for _, row in valid.iterrows():
        x, y = row.deltaf_20-row.lower_reference_20, row.deltaf_40-row.lower_reference_40
        axes[0].scatter(x, y, c='#b4473c' if row.candidate else '#3376a3', s=45)
        axes[0].annotate(row.participant, (x, y), xytext=(4, 4), textcoords='offset points', fontsize=8)
    axes[0].axhline(0, c='gray', lw=1); axes[0].axvline(0, c='gray', lw=1)
    axes[0].set(title=f'Cases with reference support (n={len(valid)})',
                xlabel='ΔF at 20% − lower reference limit (Hz)', ylabel='ΔF at 40% − lower reference limit (Hz)')
    axes[0].text(.02, .97, 'Lower-left: low at both intensities\nIndeterminate: '+', '.join(cases[~cases.classifiable].participant),
                 transform=axes[0].transAxes, fontsize=8, va='top')
    for group in ['Control', 'Sarcopenia', 'Athlete']:
        d = pics[pics.group == group]
        axes[1].scatter(d.deltaf_20, d.torque_Nm, color=COLORS[group], label=group, alpha=.85)
    r = stats.loc['excitability_primary']
    axes[1].set(title='Strength association; athletes shown for context', xlabel='ΔF at 20% contraction (Hz)', ylabel='Dorsiflexion torque (Nm)')
    axes[1].legend(fontsize=8)
    axes[1].text(.98, .02, f"Adjusted β = {r.estimate:.3f}\n95% CI {r.ci_low:.3f} to {r.ci_high:.3f}; Holm p = {r.p_holm:.3f}\nHeld-out log RMSE: {r.loo_rmse_base:.3f} → {r.loo_rmse_full:.3f}",
                 transform=axes[1].transAxes, va='bottom', ha='right', fontsize=8.5)
    fig.suptitle('Exploratory excitability candidates and the strength association')
    fig.supxlabel('Reference limits: ordinary controls adjusted for age and sex. Strength model additionally adjusts for leg mass.', fontsize=9)
    export(fig, 'excitability')

    fig, axes = plt.subplots(1, 3, figsize=(13, 4.6), layout='constrained')
    d = acute[acute.age_group == 'old']
    for treatment, label, color in [(0, 'Vehicle', '#3376a3'), (1, 'Drug', '#b4473c')]:
        values = d[d.treatment == treatment].change.to_numpy()
        axes[0].scatter(np.full(len(values), treatment)+np.linspace(-.08, .08, len(values)), values, c=color)
        axes[0].plot([treatment-.16, treatment+.16], [values.mean()]*2, c='black', lw=2)
        g = grip[grip.treatment == treatment]
        for _, row in g.iterrows():
            axes[1].plot([0, 4, 7, 8], row[['day0', 'day4', 'day7', 'day8']], c=color, alpha=.3, lw=1)
        axes[1].plot([0, 4, 7, 8], g[['day0', 'day4', 'day7', 'day8']].mean(), 'o-', c=color, label=label, lw=2)
        m = mouse[mouse.treatment == treatment]
        for _, row in m.iterrows():
            axes[2].plot([0, 1], [row.baseline, row.post], c=color, alpha=.28)
        axes[2].plot([0, 1], [m.baseline.mean(), m.post.mean()], 'o-', c=color, label=label, lw=2)
    axes[0].set(xticks=[0, 1], xticklabels=['Vehicle (n=3)', 'Drug (n=9)'], ylabel='Change in stimulated force AUC (g·s)', title='Old rats: acute force')
    axes[0].axhline(0, c='gray', ls=':', lw=1)
    axes[1].set(xlabel='Day (8 = washout)', ylabel='Grip strength / body weight (g/g)', title='Old rats: grip strength', xticks=[0, 4, 7, 8])
    axes[1].legend(fontsize=8)
    axes[2].set(xticks=[0, 1], xticklabels=['Before', 'After'], ylabel='Signed CMAP change at 50 Hz (%)', title='Old mice: transmission')
    for ax, name in zip(axes, ['rat_acute_change', 'rat_grip_on_treatment', 'mouse_rns_50Hz']):
        ax.text(.02, -.28, result_label(stats.loc[name]), transform=ax.transAxes, va='top', fontsize=9)
    fig.suptitle('Animal intervention evidence: stimulated force, grip strength and transmission')
    export(fig, 'animal_interventions')
