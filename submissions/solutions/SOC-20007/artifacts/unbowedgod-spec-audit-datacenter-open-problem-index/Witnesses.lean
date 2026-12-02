/-!
Exact witnesses for the SOC-20007 specification audit (Lean core only, no Mathlib).

They concern the Drop-The-Larger-Hopeless (DTLH) policy of Harchol-Balter (2021), Section 7.2, whose
distance from optimality is posed there as an open problem, and the 99th-percentile objective of
Section 7.3.  Times are naturals (integer time units); `K` is the response-time goal.
-/
namespace SOC20007

/-! ### W1. Replacing a *waiting* larger job is always safe.
`w` is the work ahead of the arrival `j`, `k` a waiting (unstarted) job counted in `w`. -/

theorem waiting_swap_safe {w j k K : Nat} (hw : w ≤ K) (hk : k ≤ w) (hjk : j < k) :
    w - k + j ≤ K := by omega

/-! ### W2. The source's wording compares job *sizes*.  If the larger job is the one *in service*,
only its remaining work `r < k` is freed, and the swap can leave the arrival hopeless: the policy then
drops both.  (`K = 10`, 9 units of work ahead of which the job in service has size 8 and remaining 1,
arrival of size 5.) -/

/-- DTLH as literally worded would discard the in-service job here, since `5 < 8` and `9 + 5 > 10` ... -/
theorem in_service_trigger : (5 : Nat) < 8 ∧ 9 + 5 > 10 := by decide
/-- ... and the arrival still cannot finish in time. -/
theorem in_service_swap_unsafe : ¬ (9 - 1 + 5 ≤ 10) := by decide

/-- The two readings give different numbers of missed deadlines on this state: dropping the arrival
alone costs one miss; dropping the in-service job and then the still-hopeless arrival costs two. -/
def missesWaitingOnly : Nat := 1
def missesLiteral : Nat := (if 9 - 1 + 5 ≤ 10 then 1 else 2)
theorem readings_differ : missesWaitingOnly < missesLiteral := by decide

/-! ### W3. Under the waiting-only reading, DTLH is not optimal and its gap is at least a factor `m`
on finite traces: a job of size `K` starts service, then `m ≤ K` unit jobs arrive at the same instant.
All unit jobs are hopeless and no *waiting* job is larger, so DTLH misses `m`; serving the unit jobs
first and abandoning the large one misses 1. -/

/-- Misses of waiting-only DTLH on the trace: each unit job sees `K` units of in-service work. -/
def dtlhMisses (K m : Nat) : Nat := ((List.range m).filter fun _ => K < K + 1).length
/-- Misses when the unit jobs go first: unit job `i` finishes at `i+1`, and the large job at `m+K`. -/
def altMisses (K m : Nat) : Nat :=
  ((List.range m).filter fun i => K < i + 1).length + (if K < m + K then 1 else 0)

theorem dtlh_misses (K m : Nat) : dtlhMisses K m = m := by
  unfold dtlhMisses
  rw [List.filter_eq_self.2 (by intro a _; simp)]
  simp

theorem alt_misses {K m : Nat} (hm : 0 < m) (hK : m ≤ K) : altMisses K m = 1 := by
  unfold altMisses
  have h : ((List.range m).filter fun i => decide (K < i + 1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    have := List.mem_range.1 hi
    simp only [decide_eq_true_eq]
    omega
  rw [h]
  have : K < m + K := by omega
  simp [this]

/-- No finite worst-case ratio exists, so the open "how close to optimal" question is meaningful only
for a stated stochastic model. -/
theorem no_finite_worst_case_ratio :
    ∀ c : Nat, ∃ K m, 0 < altMisses K m ∧ c * altMisses K m < dtlhMisses K m := by
  intro c
  refine ⟨c + 1, c + 1, ?_, ?_⟩
  · rw [alt_misses (by omega) (by omega)]; omega
  · rw [alt_misses (by omega) (by omega), dtlh_misses]; omega

/-! ### W4. The 99th-percentile loophole (Section 7.3): with 100 jobs, starving one job forever leaves
the 99th-percentile (99th smallest) response time unchanged, however late that job finishes. -/

/-- Response times: 99 jobs at 1, the starved job at `x`. -/
def resp (x : Nat) : List Nat := List.replicate 99 1 ++ [x]

theorem p99_blind (x : Nat) : (resp x)[98]? = some 1 := by
  unfold resp
  rw [List.getElem?_append_left (by simp)]
  simp [List.getElem?_replicate]

end SOC20007
