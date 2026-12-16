/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTPhaseColumn

@[expose] public section

/-!
# Relative phase correction of the two recorded estimates

The postprocessing in Proposition 2.3 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
takes the two unitary estimates, forms their cross matrix and row ratios,
and removes the robustly estimated relative phases. The final bound
retains the printed constant (25), using the joint row estimate for small
tolerance and the diameter bound for larger tolerance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The known correction from the recorded first and second unitary estimates. -/
def hkotRecoverPhases (F V G : Mat) (k : Fin D) : Mat :=
  V * (diagonal (fun j => hkotUnitPhase (hkotPhaseMedian (Gᴴ * V) F k j)))ᴴ

/-- The recorded correction remains unitary at every pair of unitary estimates,
including the zero-denominator and zero-median branches. -/
theorem hkot_recover_phases_unitary (F V G : Mat) (k : Fin D)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    hkotRecoverPhases F V G k ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  unfold hkotRecoverPhases
  apply mul_mem hV
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mem (hkot_phase_diagonal_unitary (hkotPhaseMedian (Gᴴ * V) F k))

/-- Cross-multiplying the learned estimates gives Eq. (34) of the source. -/
theorem hkot_phase_cross_error (Z F V G : Mat)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin D) ℂ) (hF : F ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (p q : Fin D → ℂ) (hq : ∀ i, ‖q i‖ = 1)
    (ε : ℝ) (hfirst : ‖V - Z * diagonal p‖ ≤ ε)
    (hsecond : ‖G - Z * Fᴴ * diagonal q‖ ≤ ε) :
    ‖Gᴴ * V - diagonal (fun i => star (q i)) * F * diagonal p‖ ≤ 2 * ε := by
  let X := Z * Fᴴ * diagonal q
  let Y := Z * diagonal p
  have hFh : Fᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hF
  have hX : X ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    mul_mem (mul_mem hZ hFh) (diagonal_mem_unitaryGroup q hq)
  have hXh : Xᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hX
  have hZZ : Zᴴ * Z = 1 := Unitary.star_mul_self_of_mem hZ
  have hXY : Xᴴ * Y = diagonal (fun i => star (q i)) * F * diagonal p := by
    dsimp only [X, Y]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    calc
      _ = diagonal (fun i => star (q i)) * F * (Zᴴ * Z) * diagonal p := by noncomm_ring
      _ = _ := by rw [hZZ, mul_one]
  rw [← hXY, show Gᴴ * V - Xᴴ * Y = (G - X)ᴴ * V + Xᴴ * (V - Y) by
    rw [Matrix.conjTranspose_sub]; noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hV, CStarRing.norm_mem_unitary_mul _ hXh,
    ← Matrix.star_eq_conjTranspose, norm_star]
  change ‖G - X‖ ≤ ε at hsecond
  change ‖V - Y‖ ≤ ε at hfirst
  linarith only [hfirst, hsecond]

/-- The source median-based correction achieves the printed global phase bound (25epsilon)
from the two aligned inputs of Eq. (33). -/
theorem hkot_relative_phase_recovery (k : Fin D) (Z F V G : Mat)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin D) ℂ) (hF : F ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hflat : ∀ i j, ‖F i j‖ = (Real.sqrt (D : ℝ))⁻¹)
    (p q : Fin D → ℂ) (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hfirst : ‖V - Z * diagonal p‖ ≤ ε)
    (hsecond : ‖G - Z * Fᴴ * diagonal q‖ ≤ ε) :
    hkotRecoverPhases F V G k ∈ Matrix.unitaryGroup (Fin D) ℂ ∧
      ‖p k • Z - hkotRecoverPhases F V G k‖ ≤ 25 * ε := by
  have hout := hkot_recover_phases_unitary F V G k hV
  refine ⟨hout, ?_⟩
  let ζ := p k
  let Z₀ := ζ • Z
  have hζ : ζ ≠ 0 := norm_pos_iff.mp (by change 0 < ‖p k‖; rw [hp]; norm_num)
  have hZ₀ : Z₀ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    have he : Z₀ = Z * diagonal (fun _ => ζ) := by
      ext i j
      simp only [Z₀, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
      exact mul_comm _ _
    rw [he]
    exact mul_mem hZ (diagonal_mem_unitaryGroup _ (fun _ => hp k))
  by_cases hsmall : ε ≤ 1 / 12
  · let rel (j : Fin D) := p j / ζ
    have hrel (j : Fin D) : ‖rel j‖ = 1 := by
      dsimp only [rel, ζ]
      rw [norm_div, hp, hp, div_one]
    have hEq : Z₀ * diagonal rel = Z * diagonal p := by
      ext i j
      simp only [Z₀, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, rel]
      field_simp [hζ]
    have hcross := hkot_phase_cross_error Z F V G hZ hF hV p q hq ε hfirst hsecond
    have hmed := hkot_flat_columns_median_error k F (Gᴴ * V) (fun i => star (q i)) p
      (fun i => by rw [norm_star, hq]) hp hflat ε hε hsmall hcross
    have hcol : ‖Z₀ * diagonal rel - V‖ ≤ ε := by
      rw [hEq, norm_sub_rev]
      exact hfirst
    have hround := (hkot_column_phase_rounding Z₀ V hZ₀ hV rel
      (hkotPhaseMedian (Gᴴ * V) F k) ε (12 * ε) (by positivity) hrel hmed hcol).2
    change ‖Z₀ - hkotRecoverPhases F V G k‖ ≤ _
    exact hround.trans_eq (by ring)
  · let : Nonempty (Fin D) := ⟨k⟩
    have h1 := CStarRing.norm_coe_unitary (⟨Z₀, hZ₀⟩ : Matrix.unitaryGroup (Fin D) ℂ)
    have h2 := CStarRing.norm_coe_unitary
      (⟨hkotRecoverPhases F V G k, hout⟩ : Matrix.unitaryGroup (Fin D) ℂ)
    change ‖Z₀ - hkotRecoverPhases F V G k‖ ≤ _
    exact (norm_sub_le _ _).trans (by
      change ‖Z₀‖ = 1 at h1
      change ‖hkotRecoverPhases F V G k‖ = 1 at h2
      rw [h1, h2]
      linarith only [lt_of_not_ge hsmall])

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
