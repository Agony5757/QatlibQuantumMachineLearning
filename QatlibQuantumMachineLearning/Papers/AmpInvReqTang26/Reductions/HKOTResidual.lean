/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTPhaseTop

@[expose] public section

/-!
# Orthogonal residual of the positive-phase pure estimate

Equation (20) of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
separates the input amplitude from the orthogonal error direction.
The normalized nonzero residual has the stated amplitudes and is
continuous and equivariant on its domain. The zero residual has zero
error amplitude.
-/

set_option autoImplicit false

open InnerProductSpace Submodule
open scoped InnerProductSpace

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The estimated vector with its component along the normalized input removed. -/
def hkotOrthResidual (ψ v : E) : E := v - inner ℂ ψ v • ψ

/-- The direction of the orthogonal component, with value zero at zero residual. -/
def hkotResidualDirection (ψ v : E) : E :=
  (‖hkotOrthResidual ψ v‖ : ℂ)⁻¹ • hkotOrthResidual ψ v

/-- A normalized input is orthogonal to the residual. -/
theorem hkot_residual_orthogonal (ψ v : E) (hψ : ‖ψ‖ = 1) :
    inner ℂ ψ (hkotOrthResidual ψ v) = 0 := by
  rw [hkotOrthResidual, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  norm_num

/-- The residual squared norm is the pure infidelity for normalized input and estimate. -/
theorem hkot_residual_norm_sq (ψ v : E) (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1) :
    ‖hkotOrthResidual ψ v‖ ^ 2 = 1 - ‖inner ℂ ψ v‖ ^ 2 := by
  let K := (ℂ ∙ ψ)
  have hK : K.starProjection v = inner ℂ ψ v • ψ :=
    starProjection_unit_singleton ℂ hψ v
  have hR : Kᗮ.starProjection v = hkotOrthResidual ψ v := by
    have h := K.starProjection_add_starProjection_orthogonal v
    rw [hK] at h
    unfold hkotOrthResidual
    exact eq_sub_of_add_eq' h
  have h := norm_sq_eq_add_norm_sq_starProjection v K
  rw [hK, hR, norm_smul, hv, hψ, mul_one, one_pow] at h
  linarith

/-- The normalized nonzero residual is a unit vector in the input's orthogonal complement. -/
theorem hkot_residual_direction_unit (ψ v : E) (hψ : ‖ψ‖ = 1)
    (hn : hkotOrthResidual ψ v ≠ 0) :
    ‖hkotResidualDirection ψ v‖ = 1 ∧ inner ℂ ψ (hkotResidualDirection ψ v) = 0 := by
  have hp : 0 < ‖hkotOrthResidual ψ v‖ := norm_pos_iff.mpr hn
  constructor
  · unfold hkotResidualDirection
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
      inv_mul_cancel₀ hp.ne']
  · simp only [hkotResidualDirection, inner_smul_right, hkot_residual_orthogonal ψ v hψ, mul_zero]

/-- The positively aligned estimate has the exact source decomposition with the square roots
of its fidelity and infidelity. -/
theorem hkot_positive_residual_decomposition (ψ v : E) (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1)
    (hi : (inner ℂ ψ v).im = 0) (hr : 0 ≤ (inner ℂ ψ v).re) :
    let ε := 1 - ‖inner ℂ ψ v‖ ^ 2
    v = (Real.sqrt (1 - ε) : ℂ) • ψ + (Real.sqrt ε : ℂ) • hkotResidualDirection ψ v := by
  intro ε
  have hreal : inner ℂ ψ v = ((inner ℂ ψ v).re : ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rw [Complex.ofReal_im, hi]
  have hnorm : ‖inner ℂ ψ v‖ = (inner ℂ ψ v).re := by
    conv_lhs => rw [hreal]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hmain : Real.sqrt (1 - ε) = ‖inner ℂ ψ v‖ := by
    rw [show 1 - ε = ‖inner ℂ ψ v‖ ^ 2 by dsimp [ε]; abel, Real.sqrt_sq (norm_nonneg _)]
  have herror : Real.sqrt ε = ‖hkotOrthResidual ψ v‖ := by
    change Real.sqrt (1 - ‖inner ℂ ψ v‖ ^ 2) = _
    rw [← hkot_residual_norm_sq ψ v hψ hv, Real.sqrt_sq (norm_nonneg _)]
  rw [hmain, herror, hnorm, ← hreal]
  have heq : (‖hkotOrthResidual ψ v‖ : ℂ) • hkotResidualDirection ψ v = hkotOrthResidual ψ v := by
    by_cases hn : hkotOrthResidual ψ v = 0
    · simp [hkotResidualDirection, hn]
    have hnc : (‖hkotOrthResidual ψ v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
    rw [hkotResidualDirection, smul_smul, mul_inv_cancel₀ hnc, one_smul]
  rw [heq, hkotOrthResidual]
  abel

/-- The residual varies continuously before forming the normalized direction. -/
theorem hkot_residual_continuous (ψ : E) : Continuous (hkotOrthResidual ψ) := by
  unfold hkotOrthResidual
  exact continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)

/-- The normalized residual direction is continuous on the nonzero-residual set. -/
theorem hkot_residual_direction_continuous (ψ : E) :
    ContinuousOn (hkotResidualDirection ψ) {v | hkotOrthResidual ψ v ≠ 0} := by
  let s := {v | hkotOrthResidual ψ v ≠ 0}
  have hr : Continuous (hkotOrthResidual ψ) := hkot_residual_continuous ψ
  have hnorm : Continuous (fun v => (‖hkotOrthResidual ψ v‖ : ℂ)) :=
    Complex.continuous_ofReal.comp hr.norm
  have hi : ContinuousOn (fun v => (‖hkotOrthResidual ψ v‖ : ℂ)⁻¹) s :=
    hnorm.continuousOn.inv₀ (fun v hv => by exact_mod_cast norm_ne_zero_iff.mpr hv)
  exact hi.smul hr.continuousOn

/-- Under a unitary isometry fixing the input, the normalized direction rotates, including
the zero value at zero residual. -/
theorem hkot_residual_direction_covariant (ψ v : E) (T : E ≃ₗᵢ[ℂ] E) (hfix : T ψ = ψ) :
    hkotResidualDirection ψ (T v) = T (hkotResidualDirection ψ v) := by
  have hin : inner ℂ ψ (T v) = inner ℂ ψ v := by
    conv_lhs => rw [← hfix]
    exact T.inner_map_map ψ v
  have hR : hkotOrthResidual ψ (T v) = T (hkotOrthResidual ψ v) := by
    simp only [hkotOrthResidual, hin, map_sub, map_smul, hfix]
  simp only [hkotResidualDirection, hR, T.norm_map, map_smul]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
