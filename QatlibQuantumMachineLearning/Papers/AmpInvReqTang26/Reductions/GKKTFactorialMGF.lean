/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Moments.Basic

@[expose] public section

/-!
# Exponential moments from factorial moments

This is the scalar step used to convert the factorial moment control
in [Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1),
Lemma 4, into a Chernoff estimate.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A real centered observation with absolute moments bounded by C^p p! has moment-generating
function bounded by exp(2 C²t²) whenever |t| C≤1/2. -/
theorem gkkt_mgf_of_factorial_moments [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : ∀ p : ℕ, Integrable (fun x => X x ^ p) μ)
    (hcenter : ∫ x, X x ∂μ = 0) {C t : ℝ} (hC : 0 ≤ C)
    (hCbound : ∀ p : ℕ, (∫ x, |X x| ^ p ∂μ) ≤ C ^ p * p.factorial)
    (ht : |t| * C ≤ 1 / 2) :
    mgf X μ t ≤ Real.exp (2 * C ^ 2 * t ^ 2) := by
  let F (p : ℕ) (x : Ω) := (t * X x) ^ p / (p.factorial : ℝ)
  let r := |t| * C
  have hr : 0 ≤ r := mul_nonneg (abs_nonneg _) hC
  have hr' : r < 1 := lt_of_le_of_lt ht (by norm_num)
  have hgeom : Summable (fun p : ℕ => r ^ p) := summable_geometric_of_lt_one hr hr'
  have hFi (p : ℕ) : Integrable (F p) μ := by
    simp only [F, mul_pow, div_eq_mul_inv]
    exact ((hX p).const_mul _).mul_const _
  have hFn (p : ℕ) : (∫ x, ‖F p x‖ ∂μ) ≤ r ^ p := by
    have hfac : (0 : ℝ) < p.factorial := by positivity
    have hnorm (x : Ω) : ‖F p x‖ = (|t| ^ p / (p.factorial : ℝ)) * |X x| ^ p := by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hfac, abs_pow, abs_mul, mul_pow]
      ring
    simp_rw [hnorm, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hCbound p) (by positivity)).trans_eq (by
      rw [show (|t| ^ p / (p.factorial : ℝ)) * (C ^ p * p.factorial) =
        |t| ^ p * C ^ p by field_simp]
      exact (mul_pow _ _ _).symm)
  have hsumNorm : Summable (fun p : ℕ => ∫ x, ‖F p x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg (F n x))) hFn hgeom
  have hsumInt : Summable (fun p : ℕ => ∫ x, F p x ∂μ) :=
    hsumNorm.of_norm_bounded (fun n => norm_integral_le_integral_norm _)
  have hexp : mgf X μ t = ∑' p : ℕ, ∫ x, F p x ∂μ := by
    rw [mgf, integral_tsum_of_summable_integral_norm hFi hsumNorm]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
      simpa only [Real.exp_eq_exp_ℝ, F] using
        (NormedSpace.expSeries_div_hasSum_exp (t * X x)).tsum_eq.symm))
  have hzero : (∫ x, F 0 x ∂μ) = 1 := by norm_num [F]
  have hone : (∫ x, F 1 x ∂μ) = 0 := by simp [F, integral_const_mul, hcenter]
  have htail :
      (∑' p : ℕ, ∫ x, F (p + 2) x ∂μ) ≤ ∑' p : ℕ, r ^ (p + 2) := by
    have hleft := (summable_nat_add_iff 2).2 hsumInt
    have hright := (summable_nat_add_iff 2).2 hgeom
    exact hleft.tsum_le_tsum (fun p =>
      (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (hFn (p + 2)))) hright
  have htsum : (∑' p : ℕ, r ^ (p + 2)) = r ^ 2 / (1 - r) := by
    simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hr hr']
    rw [div_eq_mul_inv, mul_comm]
  have hbound : r ^ 2 / (1 - r) ≤ 2 * r ^ 2 := by
    apply (div_le_iff₀ (sub_pos.mpr hr')).mpr
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1 - 2 * r by linarith)]
  calc
    _ = 1 + ∑' p : ℕ, ∫ x, F (p + 2) x ∂μ := by
      rw [hexp, ← hsumInt.sum_add_tsum_nat_add 2]
      simp [Finset.sum_range_succ, hzero, hone]
    _ ≤ 1 + 2 * r ^ 2 := add_le_add (le_refl _) (htail.trans (htsum.le.trans hbound))
    _ ≤ _ := by
      rw [show 2 * C ^ 2 * t ^ 2 = 2 * r ^ 2 by dsimp [r]; rw [mul_pow, sq_abs]; ring]
      rw [add_comm (1 : ℝ) (2 * r ^ 2)]
      exact Real.add_one_le_exp (2 * r ^ 2)

end Qatlib.Papers.AmpInvReqTang26.Reductions
