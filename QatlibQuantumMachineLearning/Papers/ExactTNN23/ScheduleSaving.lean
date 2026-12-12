module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.ScanStopping
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Strict savings of the first variable-shot schedule

A telescoping majorant gives the comparison of Proposition 3.4 in
arXiv:2309.00561v1, Eqs. (31)–(33), with an explicit threshold. The argument
also allows rounding the real shot count upward at every depth.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset Real

/-- The relative size uₘ of Eq. (34), before inserting the domain cardinality. -/
noncomputable def classFraction (m : ℕ) : ℝ :=
  Real.sin (π / (2 * (2 * m + 3))) ^ 2

/-- The real-valued shot count in Eqs. (31)–(32). -/
noncomputable def classShots (n m : ℕ) : ℝ :=
  let N := classFraction m * (2 : ℝ) ^ n
  max 5 (N * Real.log N)

/-- The ratio in Eq. (34) is a valid probability. -/
private theorem fraction_mem (m : ℕ) : 0 ≤ classFraction m ∧ classFraction m ≤ 1 := by
  unfold classFraction
  refine ⟨sq_nonneg _, ?_⟩
  nlinarith [Real.sin_sq_add_cos_sq (π / (2 * (2 * m + 3))),
    sq_nonneg (Real.cos (π / (2 * (2 * m + 3))))]

/-- A rational majorant for the tail avoids estimating an infinite zeta sum. -/
private theorem fraction_tail (m : ℕ) :
    classFraction m ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
  let x := π / (2 * (2 * m + 3))
  have hx : 0 ≤ x := by unfold x; positivity
  have hxπ : x ≤ π := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) m)]
  have hs : Real.sin x ≤ 2 / (2 * (m : ℝ) + 3) := by
    refine (Real.sin_le hx).trans ?_
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (Nat.cast_nonneg (α := ℝ) m),
      Real.pi_le_four]
  refine (pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hx hxπ) hs 2).trans ?_
  field_simp
  nlinarith

/-- The sum through depth M is at most 3/4, using the exact first term and
a telescoping tail. This suffices for the strict comparison in Eq. (33). -/
theorem classFraction_sum (M : ℕ) :
    (∑ m ∈ range (M + 1), classFraction m) ≤ 3 / 4 - 1 / ((M : ℝ) + 2) := by
  induction M with
  | zero =>
    simp only [sum_range_one, classFraction, Nat.cast_zero, mul_zero, zero_add]
    norm_num [Real.sin_pi_div_six]
  | succ M ih =>
    rw [sum_range_succ]
    have h := fraction_tail (M+1)
    push_cast at h ⊢
    rw [show (M : ℝ) + 1 + 1 = M + 2 by ring] at h
    linarith

/-- The cap chosen by the original minimum angle costs at most √(2ⁿ) iterations. -/
theorem fullCap_sqrt (n : ℕ) : (angleCap (minAngle n) : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ n) := by
  have ht : 0 < minAngle n := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hl : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hi : (((2 : ℝ) ^ n)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hl
  have hs : Real.sin (minAngle n) = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
    rw [minAngle, Real.sin_arcsin (by linarith [Real.sqrt_nonneg (((2 : ℝ) ^ n)⁻¹)])
      (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hi), Real.sqrt_inv]
  have h := Real.sin_le ht.le
  rw [hs, ← one_div, div_le_iff₀ (by positivity)] at h
  refine (Nat.floor_le (by positivity : 0 ≤ π / (4 * minAngle n))).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.pi_le_four]

/-- Each real-valued shot count is bounded by a fixed overhead plus a linear contribution. -/
private theorem classShots_le (n m : ℕ) : classShots n m ≤
    5 + classFraction m * ((2 : ℝ) ^ n * Real.log ((2 : ℝ) ^ n)) := by
  let D := (2 : ℝ) ^ n
  let N := classFraction m * D
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hl : 0 ≤ N := mul_nonneg (fraction_mem m).1 (by linarith)
  have hu : N ≤ D := mul_le_of_le_one_left (by linarith) (fraction_mem m).2
  have hlog := Real.log_nonneg hD
  change max 5 (N * Real.log N) ≤ 5 + classFraction m * (D * Real.log D)
  rw [← mul_assoc]
  change max 5 (N * Real.log N) ≤ 5 + N * Real.log D
  apply max_le (le_add_of_nonneg_right (mul_nonneg hl hlog))
  rcases hl.eq_or_lt with h | h
  · rw [← h]; simp
  · exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log h hu) hl)
      (le_add_of_nonneg_left (by norm_num))

/-- Proposition 3.4 holds even when each individual depth receives its ceiling number
of shots. The stated threshold n ≥ 8 is sufficient. -/
theorem rounded_shots_saving {n : ℕ} (hn : 8 ≤ n) :
    (∑ m ∈ range (angleCap (minAngle n) + 1), (⌈classShots n m⌉₊ : ℝ)) <
      (2 : ℝ) ^ n * Real.log ((2 : ℝ) ^ n) := by
  let M := angleCap (minAngle n)
  let D := (2 : ℝ) ^ n
  have hD : 256 ≤ D := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    norm_num at h
    exact h
  have hroot : 16 ≤ Real.sqrt D := by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; exact hD
  have hlog : 4 ≤ Real.log D := by
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
    unfold D
    rw [Real.log_pow]
    nlinarith
  have hcap : (M : ℝ) ≤ Real.sqrt D := fullCap_sqrt n
  have hcost : 6 * ((M : ℝ) + 1) < D := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ D)]
  have hpoint (m : ℕ) : (⌈classShots n m⌉₊ : ℝ) ≤ 6 + classFraction m * (D * Real.log D) := by
    have hp : 0 ≤ classShots n m := le_trans (by norm_num : (0 : ℝ) ≤ 5) (le_max_left _ _)
    have h := Nat.ceil_lt_add_one hp
    unfold D
    linarith [classShots_le n m]
  refine (sum_le_sum (s := range (M+1)) (fun m _ => hpoint m)).trans_lt ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]
  push_cast
  have hf : (∑ m ∈ range (M + 1), classFraction m) ≤ 3 / 4 :=
    (classFraction_sum M).trans (sub_le_self _ (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hf (show 0 ≤ D * Real.log D from
    mul_nonneg (by linarith) (by linarith))
  change _ < D * Real.log D
  nlinarith

/-- Eq. (33) in the source's real-valued convention. -/
theorem classShots_saving {n : ℕ} (hn : 8 ≤ n) :
    (∑ m ∈ range (angleCap (minAngle n) + 1), classShots n m) <
      (2 : ℝ) ^ n * Real.log ((2 : ℝ) ^ n) :=
  lt_of_le_of_lt (sum_le_sum fun _ _ => Nat.le_ceil _) (rounded_shots_saving hn)

end QatlibQuantumMachineLearning.Papers.ExactTNN23
