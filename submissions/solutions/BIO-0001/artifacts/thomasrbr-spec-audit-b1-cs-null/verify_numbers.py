"""Checks every key_numbers entry of the audit against results/cycle1/{DEV,CONFIRM}/summary.json."""
import json, sys
from pathlib import Path
W, AUDIT = Path(sys.argv[1]), Path(sys.argv[2])
D = json.loads((W / "results/cycle1/DEV/summary.json").read_text(encoding="utf-8"))
C = json.loads((W / "results/cycle1/CONFIRM/summary.json").read_text(encoding="utf-8"))
K = json.loads(AUDIT.read_text(encoding="utf-8"))["payload"]["key_numbers"]
G = ["bioemu","peptron","idp-o","esmflow","alphafold","boltz2","esmfold","boltz1x","idpfold","idpgan","idpsam","peptron-base"]
def rate(S, k, ch, f="pass_CA"):
    t = S["H2"][k][ch][f]; return [t["rate"], t["ci95"][0], t["ci95"][1]]
def rho(S, g):
    r = S[f"rho|{g}|UCB"]; return [r["rho"], r["ci95"][0], r["ci95"][1]]
def pd(S, k, ch):
    t = S["H2"][k][ch]["paired_passCA_null_minus_chain"]; return [t["diff"], t["ci95"][0], t["ci95"][1]]
ref = {
 "clusters_DEV_CONFIRM_cohort_a": [D["H2"]["a|centered"]["null"]["pass_CA"]["n_clusters"], C["H2"]["a|centered"]["null"]["pass_CA"]["n_clusters"]],
 "null_pass_CA_centered_DEV": rate(D,"a|centered","null"), "null_pass_CA_centered_CONFIRM": rate(C,"a|centered","null"),
 "null_pass_CA_and_CB_centered_DEV": rate(D,"a|centered","null","pass_both"), "null_pass_CA_and_CB_centered_CONFIRM": rate(C,"a|centered","null","pass_both"),
 "null_pass_CA_uncentered_DEV": rate(D,"a|raw","null"), "null_pass_CA_uncentered_CONFIRM": rate(C,"a|raw","null"),
 "null_pass_CA_cohort_b_DEV": rate(D,"b|centered","null"), "null_pass_CA_cohort_b_CONFIRM": rate(C,"b|centered","null"),
 "null_median_CA_rmse_ppm_DEV_CONFIRM": [D["H2"]["a|centered"]["null"]["rmse_CA_quartiles"][1], C["H2"]["a|centered"]["null"]["rmse_CA_quartiles"][1]],
 "bioemu_ucbshift_pass_CA_DEV": rate(D,"a|centered","bioemu|UCB"), "bioemu_ucbshift_pass_CA_CONFIRM": rate(C,"a|centered","bioemu|UCB"),
 "bioemu_ucbshift_median_CA_rmse_ppm_DEV_CONFIRM": [D["H2"]["a|centered"]["bioemu|UCB"]["rmse_CA_quartiles"][1], C["H2"]["a|centered"]["bioemu|UCB"]["rmse_CA_quartiles"][1]],
 "paired_null_minus_bioemu_pass_CA_DEV": pd(D,"a|centered","bioemu|UCB"), "paired_null_minus_bioemu_pass_CA_CONFIRM": pd(C,"a|centered","bioemu|UCB"),
 "null_lower_CA_rmse_than_bioemu_DEV": rate(D,"a|centered","bioemu|UCB","null_better_CA"), "null_lower_CA_rmse_than_bioemu_CONFIRM": rate(C,"a|centered","bioemu|UCB","null_better_CA"),
 "bioemu_sparta_pass_CA_DEV": rate(D,"a|centered","bioemu|SPARTA"), "bioemu_sparta_pass_CA_CONFIRM": rate(C,"a|centered","bioemu|SPARTA"),
 "idpfold_ucbshift_pass_CA_DEV": rate(D,"a|centered","idpfold|UCB"), "idpfold_ucbshift_pass_CA_CONFIRM": rate(C,"a|centered","idpfold|UCB"),
 "idpfold_sparta_pass_CA_DEV": rate(D,"a|centered","idpfold|SPARTA"), "idpfold_sparta_pass_CA_CONFIRM": rate(C,"a|centered","idpfold|SPARTA"),
 "idpgan_ucbshift_pass_CA_centered_DEV": rate(D,"a|centered","idpgan|UCB"), "idpgan_ucbshift_pass_CA_centered_CONFIRM": rate(C,"a|centered","idpgan|UCB"),
 "idpgan_ucbshift_pass_CA_uncentered_DEV": rate(D,"a|raw","idpgan|UCB"), "idpgan_ucbshift_pass_CA_uncentered_CONFIRM": rate(C,"a|raw","idpgan|UCB"),
 "rho_bioemu_ucbshift_DEV": rho(D,"bioemu"), "rho_bioemu_ucbshift_CONFIRM": rho(C,"bioemu"),
 "rho_idpgan_ucbshift_DEV": rho(D,"idpgan"), "rho_idpgan_ucbshift_CONFIRM": rho(C,"idpgan"),
 "pooled_skill_vs_null_bioemu_ucbshift_DEV_CONFIRM": [D["skill_raw|bioemu|UCB"], C["skill_raw|bioemu|UCB"]],
 "pooled_skill_vs_null_idpfold_ucbshift_DEV_CONFIRM": [D["skill_raw|idpfold|UCB"], C["skill_raw|idpfold|UCB"]],
 "generators_with_skill_interval_above_zero_DEV_CONFIRM": [sum(D[f"skill_raw_ci95|{g}|UCB"][0] > 0 for g in G), sum(C[f"skill_raw_ci95|{g}|UCB"][0] > 0 for g in G)],
 "corr_null_rms_error_vs_measured_G_DEV_CONFIRM": [D["D1_corr_nullRMS_vs_measured_G"], C["D1_corr_nullRMS_vs_measured_G"]],
}
bad = [k for k, v in K.items() if not all(abs(a - b) <= 0.0015 for a, b in zip(v, ref[k]))]
missing = [k for k in K if k not in ref]
print(f"{len(K) - len(bad) - len(missing)}/{len(K)} numbers reproduced", "MISMATCH: " + ", ".join(bad) if bad else "")
sys.exit(1 if bad or missing else 0)
