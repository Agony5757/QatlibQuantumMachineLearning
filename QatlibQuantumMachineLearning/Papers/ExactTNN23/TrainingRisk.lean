module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.UpdateInvariant

/-!
# Finite adaptive training for the full-scan TNN

A finite-horizon failure probability charges both an incorrect early stop and
budget exhaustion. Its bound below uses fresh scans at the current hypothesis.
It applies to the generic set-based monomial update, before the changes to
the scan and update rule in Sections 3.2 and 4 of arXiv:2309.00561v1.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs

variable {n M s : ℕ}

/-- Exact failure mass of the bounded learner. On a no-flag record the current
hypothesis is returned. Otherwise the observed monomials are toggled and the
learner resamples at the new hypothesis. Exhaustion counts as failure. -/
noncomputable def trainingRisk (c : Reg n → Bool) (M s : ℕ) : ℕ → (Reg n → Bool) → ℝ
  | 0, _ => 1
  | t + 1, h => ∑ r : SweepRecord n M s, (sweepLaw c h M s).prob r *
      (if scannedErrors r = ∅ then (if h = c then 0 else 1)
       else trainingRisk c M s t (toggleErrors h (scannedErrors r)))

/-- The first scan's contribution to false stopping, integrated over the whole record. -/
private theorem firstStop_le (c h : Reg n → Bool) (s : ℕ) (hM : IsAngleCap (minAngle n) M) :
    (∑ r : SweepRecord n M s, (sweepLaw c h M s).prob r *
      (if scannedErrors r = ∅ then (if h = c then (0 : ℝ) else 1) else 0)) ≤ (1 / 2 : ℝ) ^ s := by
  by_cases he : h = c
  · simp [he]
  · simp only [ite_eq_right he, mul_ite, mul_one, mul_zero, scannedErrors_empty_iff]
    rw [← sum_filter]
    exact tnn_false_stop c h he hM s

/-- A sufficient budget gives an end-to-end bound for the adaptive generic learner.
Each successive application of the induction hypothesis uses the updated truth table. -/
theorem trainingRisk_le (c h : Reg n → Bool) (s t : ℕ) (hM : IsAngleCap (minAngle n) M)
    (ht : errorRank c h < t) : trainingRisk c M s t h ≤ t * (1 / 2 : ℝ) ^ s := by
  induction t generalizing h with
  | zero => omega
  | succ t ih =>
    let μ := sweepLaw c h M s
    let q := (1 / 2 : ℝ) ^ s
    let stop (r : SweepRecord n M s) : ℝ :=
      if scannedErrors r = ∅ then (if h = c then 0 else 1) else 0
    rw [trainingRisk]
    calc
      _ ≤ ∑ r, (μ.prob r * stop r + μ.prob r * (t * q)) := by
        refine sum_le_sum fun r _ => ?_
        change μ.prob r * _ ≤ _
        by_cases hr : μ.prob r = 0
        · simp [hr]
        have hd := scannedErrors_sound c h r hr
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (μ.nonneg r)
        by_cases he : scannedErrors r = ∅
        · simp only [stop, ite_eq_left he]
          exact le_add_of_nonneg_right (by unfold q; positivity)
        · simp only [stop, ite_eq_right he, zero_add]
          have hl := errorRank_toggle_lt c h (scannedErrors r) (nonempty_iff_ne_empty.mpr he) hd
          exact ih _ (by omega)
      _ ≤ q + t * q := by
        rw [sum_add_distrib, ← sum_mul, μ.sum_one, one_mul]
        exact add_le_add_left (firstStop_le c h s hM) _
      _ = _ := by unfold q; push_cast; ring

/-- A uniform cap on the number of scans, including a final confirming scan. -/
def scanBudget (n : ℕ) : ℕ := 2 ^ n * errorBase n ^ n + 1

/-- A 95-percent guarantee for the adaptive full sweep, with a sufficient
integer shot condition and a budget that already charges the last scan. -/
theorem tnn_training_95 (c h : Reg n → Bool) (hM : IsAngleCap (minAngle n) M)
    (hs : 20 * scanBudget n ≤ 2 ^ s) :
    trainingRisk c M s (scanBudget n) h ≤ 1 / 20 := by
  have ht : errorRank c h < scanBudget n := Nat.lt_succ_of_le (errorRank_le c h)
  refine (trainingRisk_le c h s (scanBudget n) hM ht).trans ?_
  rw [div_pow, one_pow, ← div_eq_mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 20)).mpr
  rw [one_mul, mul_comm]
  exact_mod_cast hs

/-- The maximum number of forward and inverse coherent preparations charged by
the full budget is obtained by summing the actual access words in every scan. -/
theorem tnn_training_preparations (n M s : ℕ) :
    (∑ _ ∈ range (scanBudget n), ∑ m ∈ range (M + 1),
      s * preparedInputQueries (preparedAAWord (graphSeed n) m)) =
      scanBudget n * (s * (M + 1) ^ 2) := by
  simp [tnn_sweep_preparations]

end QatlibQuantumMachineLearning.Papers.ExactTNN23
