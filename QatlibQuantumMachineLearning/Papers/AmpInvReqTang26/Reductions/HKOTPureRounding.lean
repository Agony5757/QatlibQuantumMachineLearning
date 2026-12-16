/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Rank-one rounding in pure-state tomography

[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v1),
Proposition 2.2, needs infidelity of order ε when the auxiliary Hermitian
matrix estimate is at operator distance of order √ε from the true
projector. The top eigenvector has this squared-error behavior by
projecting its eigenvalue equation to the orthogonal error subspace.
-/

set_option autoImplicit false

open scoped InnerProductSpace
open Submodule

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A normalized eigenvector with eigenvalue at least one half has infidelity at most 4τ²
when the operator is within τ of the true pure-state projector. -/
theorem hkot_pure_rounding (L : E →L[ℂ] E) (ψ v : E) (eigenvalue τ : ℝ)
    (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1) (hhalf : 1 / 2 ≤ eigenvalue)
    (heig : L v = (eigenvalue : ℂ) • v)
    (hclose : ‖L - (ℂ ∙ ψ).starProjection‖ ≤ τ) :
    1 - ‖⟪ψ, v⟫_ℂ‖ ^ 2 ≤ 4 * τ ^ 2 := by
  let K := ℂ ∙ ψ
  have hK : K.starProjection v = ⟪ψ, v⟫_ℂ • ψ := by
    exact starProjection_unit_singleton ℂ hψ v
  have hQ : Kᗮ.starProjection ψ = 0 :=
    starProjection_orthogonalComplement_singleton_eq_zero (𝕜 := ℂ) ψ
  have hres : Kᗮ.starProjection ((L - K.starProjection) v) =
      (eigenvalue : ℂ) • Kᗮ.starProjection v := by
    rw [sub_apply, map_sub, heig, hK, map_smul, map_smul, hQ,
      smul_zero, sub_zero]
  have hnorm := Kᗮ.norm_starProjection_apply_le ((L - K.starProjection) v)
  rw [hres, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hnorm
  have hL : ‖(L - K.starProjection) v‖ ≤ τ := by
    calc
      _ ≤ ‖L - K.starProjection‖ * ‖v‖ := (L - K.starProjection).le_opNorm v
      _ ≤ _ := by rwa [hv, mul_one]
  have hfirst := hnorm.trans hL
  have hsecond := mul_le_mul_of_nonneg_right hhalf (norm_nonneg (Kᗮ.starProjection v))
  have herr : ‖Kᗮ.starProjection v‖ ≤ 2 * τ := by linarith
  have hdecomp := norm_sq_eq_add_norm_sq_starProjection v K
  rw [hv, hK, norm_smul, hψ, mul_one] at hdecomp
  have hsquare := pow_le_pow_left₀ (norm_nonneg (Kᗮ.starProjection v)) herr 2
  nlinarith only [hdecomp, hsquare]

/-- The Rayleigh-maximizing eigenvalue is at least 1−τ, so the infidelity estimate applies
to a top eigenvector whenever the operator error is at most one half. -/
theorem hkot_pure_top_rounding (L : E →L[ℂ] E) (ψ v : E) (eigenvalue τ : ℝ)
    (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1) (hτ : τ ≤ 1 / 2)
    (heig : L v = (eigenvalue : ℂ) • v)
    (htop : ∀ w : E, ‖w‖ = 1 → (⟪w, L w⟫_ℂ).re ≤ eigenvalue)
    (hclose : ‖L - (ℂ ∙ ψ).starProjection‖ ≤ τ) :
    1 - ‖⟪ψ, v⟫_ℂ‖ ^ 2 ≤ 4 * τ ^ 2 := by
  let K := ℂ ∙ ψ
  have hK : K.starProjection ψ = ψ :=
    starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self ψ)
  have hshift : ‖L ψ - ψ‖ ≤ τ := by
    have hEq : (L - K.starProjection) ψ = L ψ - ψ := by
      simp only [sub_apply, hK]
    rw [← hEq]
    calc
      _ ≤ ‖L - K.starProjection‖ * ‖ψ‖ := (L - K.starProjection).le_opNorm ψ
      _ ≤ _ := by rwa [hψ, mul_one]
  have hlin : ⟪ψ, L ψ - ψ⟫_ℂ = ⟪ψ, L ψ⟫_ℂ - 1 := by
    rw [inner_sub_right, inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  have him := norm_inner_le_norm (𝕜 := ℂ) ψ (L ψ - ψ)
  rw [hlin, hψ, one_mul] at him
  have hreal : |(⟪ψ, L ψ⟫_ℂ).re - 1| ≤ τ := by
    have hz := Complex.abs_re_le_norm (⟪ψ, L ψ⟫_ℂ - 1)
    simpa only [Complex.sub_re, Complex.one_re] using hz.trans (him.trans hshift)
  have hbound := (abs_le.mp hreal).1
  have htopBound : 1 / 2 ≤ eigenvalue := by linarith [htop ψ hψ]
  exact hkot_pure_rounding L ψ v eigenvalue τ hψ hv htopBound heig hclose

end Qatlib.Papers.AmpInvReqTang26.Reductions
