/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTPureRounding
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

@[expose] public section

/-!
# Top-eigenvector rounding for pure-state tomography

In Proposition 2.2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
the pure estimate retains a top eigendirection of the linear inversion
matrix. The Hermitian estimate has a unit top eigenvector, and every
such output has the advertised infidelity when the operator is close
at the scale of the square root of the infidelity tolerance.
-/

set_option autoImplicit false

open InnerProductSpace Submodule
open scoped InnerProductSpace

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A symmetric finite-dimensional operator with a nonempty unit sphere has a unit eigenvector
maximizing its real quadratic form. -/
theorem hkot_top_eigenvector_exists (A : E →L[ℂ] E) (hA : A.IsSymmetric)
    (u : E) (hu : ‖u‖ = 1) :
    ∃ v : E, ∃ lam : ℝ, ‖v‖ = 1 ∧ A v = (lam : ℂ) • v ∧
      ∀ w : E, ‖w‖ = 1 → (⟪w, A w⟫_ℂ).re ≤ lam := by
  have := FiniteDimensional.proper_rclike ℂ E
  have hcard : (Metric.sphere (0 : E) 1).Nonempty := ⟨u, by simpa using hu⟩
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn hcard
    A.reApplyInnerSelf_continuous.continuousOn
  have hv1 : ‖v‖ = 1 := by simpa using hv
  have hmax' : IsMaxOn A.reApplyInnerSelf (Metric.sphere (0 : E) ‖v‖) v := by simpa only [hv1]
  let lam := A.rayleighQuotient v
  have hei : A v = (lam : ℂ) • v :=
    hA.isSelfAdjoint.eq_smul_self_of_isLocalExtrOn (Or.inr hmax'.isLocalMaxOn)
  refine ⟨v, lam, hv1, hei, fun w hw => ?_⟩
  have hw' : w ∈ Metric.sphere (0 : E) 1 := by simpa using hw
  have hle := hmax hw'
  change RCLike.re (⟪A w, w⟫_ℂ) ≤ RCLike.re (⟪A v, v⟫_ℂ) at hle
  rw [← hA.apply_clm w w]
  simpa only [lam, ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    hv1, one_pow, div_one, RCLike.re_to_complex] using hle

omit [FiniteDimensional ℂ E] in
/-- For a unit input, its rank-one operator and its orthogonal projection coincide. -/
theorem hkot_rankOne_eq_starProjection (ψ : E) (hψ : ‖ψ‖ = 1) :
    rankOne ℂ ψ ψ = (ℂ ∙ ψ).starProjection := by
  ext x : 1
  rw [rankOne_apply, starProjection_unit_singleton ℂ hψ]

omit [FiniteDimensional ℂ E] in
/-- At the square-root operator error scale from the source sample budget, any unit top
eigenvector achieves the desired pure-state infidelity. -/
theorem hkot_raw_top_vector_infidelity (A : E →L[ℂ] E) (ψ v : E) (lam ε : ℝ)
    (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (heig : A v = (lam : ℂ) • v)
    (htop : ∀ w : E, ‖w‖ = 1 → (⟪w, A w⟫_ℂ).re ≤ lam)
    (hclose : ‖A - rankOne ℂ ψ ψ‖ ≤ Real.sqrt ε / 2) :
    1 - ‖⟪ψ, v⟫_ℂ‖ ^ 2 ≤ ε := by
  have hτ : Real.sqrt ε / 2 ≤ 1 / 2 := by
    have h := Real.sqrt_le_sqrt hε'
    rw [Real.sqrt_one] at h
    linarith
  have h := hkot_pure_top_rounding A ψ v lam (Real.sqrt ε / 2) hψ hv hτ heig htop
    (by simpa only [hkot_rankOne_eq_starProjection ψ hψ] using hclose)
  convert h using 1
  rw [div_pow, Real.sq_sqrt hε]
  ring

end Qatlib.Papers.AmpInvReqTang26.Reductions
