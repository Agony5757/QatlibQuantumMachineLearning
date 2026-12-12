module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.JointReadout
public import QatlibQuantumMachineLearning.Papers.ExactTNN23.TrainingRisk

/-!
# Adaptive training under the repaired sparse scan

The learner here uses distinct flagged inputs to toggle monomial gates as in
Section 3 of arXiv:2309.00561v1. Its shot profile may vary across depths.
The statement charges the failure event over the entire adaptive run.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset Real
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs

variable {n : ℕ} {shots : ℕ → ℕ}

/-- The positive error floor of Eq. (6) is attained by flipping just the zero input. -/
theorem tnn_minimum_attained (n : ℕ) :
    let c := fun x : Reg n => decide (x = ZeroStr n)
    let h := fun _ : Reg n => false
    MeasureProb (ApplyGate (tnnGate h) (uniformExample c)) (labelOne (Reg n)) = ((2 : ℝ) ^ n)⁻¹ ∧
      ∀ θ, MeasureProb (refineRound c h θ 0) (jointFlags n) = Real.sin θ ^ 2 * ((2 : ℝ) ^ n)⁻¹ := by
  intro c h
  have herr : tnnErrors c h = {ZeroStr n} := by
    ext x
    simp [tnnErrors, c, h]
  constructor
  · rw [tnn_bitstring_error_probability, herr]
    simp
  · intro θ
    rw [refine_initial_mass, herr]
    simp

/-- The real-valued Eq. (75) size estimate with m₀=2. -/
noncomputable def refinedSize (n m : ℕ) : ℝ :=
  Real.sin (π / (2 * (2 * m + 3))) ^ 2 * (2 : ℝ) ^ n / Real.sin (π / 10) ^ 2

/-- An integer schedule for Eq. (76), rounding the real estimate upward.
The adjustable floor allows the caller to budget for several adaptive scans. -/
noncomputable def refinedShots (n floor m : ℕ) : ℕ :=
  max floor ⌈refinedSize n m * Real.log (refinedSize n m)⌉₊

/-- Applying the paper's floor of five to the repaired schedule gives a single-scan guarantee. -/
theorem joint_profile_false_stop (c h : Reg n → Bool) (hne : h ≠ c) :
    jointScanMiss c h (refinedShots n 5) ≤ 1 / 20 :=
  jointScan_false_stop_95 c h hne _ (fun _ _ => le_max_left _ _)

/-- Gather distinct inputs for which the original error bit was set. -/
noncomputable def jointErrors (r : JointRecord n shots) : Finset (Reg n) :=
  univ.filter fun x => ∃ i, (r i).2 = (x, true)

/-- No measured errors is exactly the event in the joint stopping law. -/
theorem jointErrors_empty_iff (r : JointRecord n shots) :
    jointErrors r = ∅ ↔ ∀ i, ¬ (r i).2.2 = true := by
  constructor
  · intro h i hi
    have hm : (r i).2.1 ∈ jointErrors r := mem_filter.mpr ⟨mem_univ _, i, Prod.ext rfl hi⟩
    simp [h] at hm
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
    exact h i (congrArg Prod.snd hi)

/-- Every observed error in a nonzero-probability record is a genuine mismatch. -/
theorem jointErrors_sound (c h : Reg n → Bool) (r : JointRecord n shots)
    (hr : (jointScanLaw c h shots).prob r ≠ 0) : jointErrors r ⊆ tnnErrors c h := by
  intro x hx
  obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro he
  apply hr
  change (∏ j, BornProb (jointRound c h (π / 10) j.1.val) (r j)) = 0
  apply prod_eq_zero (mem_univ i)
  have hz : r i = ((r i).1,x,true) := Prod.ext rfl hi
  rw [hz, BornProb, jointRound_flag_sound c h (π / 10) i.1.val _ _ he]
  simp

/-- The probability of exhausting the budget or returning an incorrect hypothesis,
integrated over successive resamplings from the current circuit output. -/
noncomputable def jointRisk (c : Reg n → Bool) (shots : ℕ → ℕ) : ℕ → (Reg n → Bool) → ℝ
  | 0, _ => 1
  | t + 1, h => ∑ r : JointRecord n shots, (jointScanLaw c h shots).prob r *
      (if jointErrors r = ∅ then (if h = c then 0 else 1)
       else jointRisk c shots t (toggleErrors h (jointErrors r)))

/-- The first scan's contribution is bounded before recursing on the updated hypothesis. -/
private theorem joint_first_wrong (c h : Reg n → Bool) (s : ℕ)
    (hs : ∀ m ∈ dyadicRounds (refineCap n), s ≤ shots m) :
    (∑ r : JointRecord n shots, (jointScanLaw c h shots).prob r *
      (if jointErrors r = ∅ then (if h = c then (0 : ℝ) else 1) else 0)) ≤ (1 / 2 : ℝ) ^ s := by
  by_cases he : h = c
  · simp [he]
  · simp only [ite_eq_right he, mul_ite, mul_one, mul_zero, jointErrors_empty_iff]
    rw [← sum_filter]
    exact jointScan_false_stop c h he shots s hs

/-- Adaptive failure bound for an arbitrary depth-dependent integer shot profile.
No independence between successive hypotheses is used. -/
theorem jointRisk_le (c h : Reg n → Bool) (s t : ℕ)
    (hs : ∀ m ∈ dyadicRounds (refineCap n), s ≤ shots m)
    (ht : errorRank c h < t) : jointRisk c shots t h ≤ t * (1 / 2 : ℝ) ^ s := by
  induction t generalizing h with
  | zero => omega
  | succ t ih =>
    let μ := jointScanLaw c h shots
    let q := (1 / 2 : ℝ) ^ s
    let stop (r : JointRecord n shots) : ℝ :=
      if jointErrors r = ∅ then (if h = c then 0 else 1) else 0
    rw [jointRisk]
    calc
      _ ≤ ∑ r, (μ.prob r * stop r + μ.prob r * (t * q)) := by
        refine sum_le_sum fun r _ => ?_
        change μ.prob r * _ ≤ _
        by_cases hr : μ.prob r = 0
        · simp [hr]
        have hd := jointErrors_sound c h r hr
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (μ.nonneg r)
        by_cases he : jointErrors r = ∅
        · simp only [stop, ite_eq_left he]
          exact le_add_of_nonneg_right (by unfold q; positivity)
        · simp only [stop, ite_eq_right he, zero_add]
          have hl := errorRank_toggle_lt c h (jointErrors r) (nonempty_iff_ne_empty.mpr he) hd
          exact ih _ (by omega)
      _ ≤ q + t * q := by
        rw [sum_add_distrib, ← sum_mul, μ.sum_one, one_mul]
        exact add_le_add_left (joint_first_wrong c h s hs) _
      _ = _ := by unfold q; push_cast; ring

/-- A sufficient 95 percent guarantee for the repaired sparse learner. The
adaptive budget determines the shot floor, including the final confirming scan. -/
theorem joint_training_95 (c h : Reg n → Bool) :
    let s := Nat.clog 2 (20 * scanBudget n)
    jointRisk c (refinedShots n s) (scanBudget n) h ≤ 1 / 20 := by
  intro s
  have ht : errorRank c h < scanBudget n := Nat.lt_succ_of_le (errorRank_le c h)
  have hs : 20 * scanBudget n ≤ 2 ^ s := Nat.le_pow_clog (by decide) _
  refine (jointRisk_le c h s (scanBudget n) (fun _ _ => le_max_left _ _) ht).trans ?_
  rw [div_pow, one_pow, ← div_eq_mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 20)).mpr
  rw [one_mul, mul_comm]
  exact_mod_cast hs

/-- The whole reserved coherent preparation budget, charged across every shot
in every permitted scan. A run that stops early leaves some budget unused. -/
theorem joint_training_access (n : ℕ) (shots : ℕ → ℕ) :
    (∑ _ ∈ range (scanBudget n), ∑ j : JointShot n shots,
      preparedInputQueries (preparedAAWord (jointSeed n) j.1.val)) =
      scanBudget n * ∑ m ∈ dyadicRounds (refineCap n), shots m * (2 * m + 1) := by
  simp [jointScan_access]

end QatlibQuantumMachineLearning.Papers.ExactTNN23
