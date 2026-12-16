/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Qatlib.Papers.DissipCTT11.MainResults.PureNets

@[expose] public section

/-!
# A quadratic-form net controls Hermitian operator error

[Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1),
Theorem 5 and Equation (33), reduce operator-norm concentration to
quadratic-form concentration on a finite net. The deterministic bound
below reuses the finite complex sphere cover and the operator-norm
characterization by Rayleigh quotients.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On unit vectors, the real quadratic form varies by at most twice the operator norm
times the distance of its arguments. -/
theorem gkkt_quadratic_lipschitz (A : E →L[ℂ] E) (x y : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |(⟪A x, x⟫_ℂ).re - (⟪A y, y⟫_ℂ).re| ≤ 2 * ‖A‖ * ‖x - y‖ := by
  have heq : ⟪A x, x⟫_ℂ - ⟪A y, y⟫_ℂ = ⟪A (x - y), x⟫_ℂ + ⟪A y, x - y⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    abel
  have h₁ : ‖⟪A (x - y), x⟫_ℂ‖ ≤ ‖A‖ * ‖x - y‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (A (x - y)) x
    rw [hx, mul_one] at h
    exact h.trans (A.le_opNorm (x - y))
  have h₂ : ‖⟪A y, x - y⟫_ℂ‖ ≤ ‖A‖ * ‖x - y‖ := by
    have h := A.le_opNorm y
    rw [hy, mul_one] at h
    exact (norm_inner_le_norm (𝕜 := ℂ) (A y) (x - y)).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  calc
    _ ≤ ‖⟪A x, x⟫_ℂ - ⟪A y, y⟫_ℂ‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (⟪A x, x⟫_ℂ - ⟪A y, y⟫_ℂ)
    _ ≤ ‖⟪A (x - y), x⟫_ℂ‖ + ‖⟪A y, x - y⟫_ℂ‖ := by
      rw [heq]
      exact norm_add_le _ _
    _ ≤ _ := by linarith only [h₁, h₂]

/-- Quadratic-form bounds on a quarter-net of the unit sphere imply an operator-norm
bound with factor two for a self-adjoint map. -/
theorem gkkt_norm_le_of_quarter_net (A : E →L[ℂ] E) (hA : A.IsSymmetric)
    (cover : Finset E) (hunit : ∀ y ∈ cover, ‖y‖ = 1)
    (hcover : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ cover, dist x y ≤ 1 / 4)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ y ∈ cover, |(⟪A y, y⟫_ℂ).re| ≤ b) :
    ‖A‖ ≤ 2 * b := by
  have hunitBound (x : E) (hx : ‖x‖ = 1) : |(⟪A x, x⟫_ℂ).re| ≤ b + ‖A‖ / 2 := by
    obtain ⟨y, hy, hd⟩ := hcover x hx
    rw [dist_eq_norm] at hd
    have hdiff := (gkkt_quadratic_lipschitz A x y hx (hunit y hy)).trans
      (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * ‖A‖))
    have ht := abs_sub_abs_le_abs_sub (⟪A x, x⟫_ℂ).re (⟪A y, y⟫_ℂ).re
    linarith only [hdiff, ht, hbound y hy]
  have hall (x : E) : |A.rayleighQuotient x| ≤ b + ‖A‖ / 2 := by
    by_cases hx : x = 0
    · subst x
      simp only [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
      positivity
    · let c : ℂ := (‖x‖ : ℂ)⁻¹
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hc : c ≠ 0 := by simp [c, hn.ne']
      have hx' : ‖c • x‖ = 1 := by
        rw [norm_smul]
        change ‖(‖x‖ : ℂ)⁻¹‖ * ‖x‖ = 1
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn.le]
        exact inv_mul_cancel₀ hn.ne'
      rw [← A.rayleigh_smul x hc]
      simpa only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_eq_complex_re, hx', one_pow, div_one] using hunitBound (c • x) hx'
  have hs : ‖A‖ ≤ b + ‖A‖ / 2 := calc
    _ = ⨆ x, |A.rayleighQuotient x| := A.norm_eq_iSup_rayleighQuotient hA
    _ ≤ _ := ciSup_le hall
  linarith only [hs]

/-- The quarter-net can be fixed before sampling, with at most 17^(2D) tests in
complex dimension D. This bound changes only the constant in the concentration exponent. -/
theorem gkkt_finite_operator_test (D : ℕ) :
    ∃ cover : Finset (EuclideanSpace ℂ (Fin D)), (cover.card : ℝ) ≤ 17 ^ (2 * D) ∧
      ∀ A : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D), A.IsSymmetric →
        ∀ b : ℝ, 0 ≤ b → (∀ y ∈ cover, |(⟪A y, y⟫_ℂ).re| ≤ b) → ‖A‖ ≤ 2 * b := by
  obtain ⟨cover, hunit, hcover, hcard⟩ :=
    Qatlib.Papers.DissipCTT11.MainResults.PureNets.finiteCover D (1 / 4) (by norm_num)
  refine ⟨cover, ?_, fun A hA b hb hbound =>
    gkkt_norm_le_of_quarter_net A hA cover hunit hcover b hb hbound⟩
  simpa only [show 1 + 4 / (1 / 4 : ℝ) = 17 by norm_num] using hcard

end Qatlib.Papers.AmpInvReqTang26.Reductions
