/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Unitary rounding of column phase estimates

[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v1),
Proposition 2.3, estimates the relative phases of columns via complex
coordinate medians. Normalizing these candidates on the unit circle
gives an actual unitary correction, with at most twice the coordinate
error. Its composition with the learned column matrix preserves the
operator-error estimate up to a universal constant.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- Normalize a complex phase candidate, assigning phase one at zero. -/
noncomputable def hkotUnitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- The normalized phase has unit norm. -/
theorem hkot_unit_phase_norm (z : ℂ) : ‖hkotUnitPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hkotUnitPhase, hz]
  · simp [hkotUnitPhase, hz]

/-- Unit-circle normalization increases the error to a unit phase by at most a factor of two. -/
theorem hkot_unit_phase_error (z u : ℂ) (hu : ‖u‖ = 1) :
    ‖hkotUnitPhase z - u‖ ≤ 2 * ‖z - u‖ := by
  have hr : (‖z‖ : ℂ) * hkotUnitPhase z = z := by
    by_cases hz : z = 0
    · simp [hkotUnitPhase, hz]
    · have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
      rw [hkotUnitPhase, ite_eq_right hz]
      field_simp
  have hmove : ‖hkotUnitPhase z - z‖ = |1 - ‖z‖| := by
    rw [show hkotUnitPhase z - z = ((1 : ℂ) - (‖z‖ : ℂ)) * hkotUnitPhase z by
          rw [sub_mul, one_mul, hr],
      norm_mul, hkot_unit_phase_norm, mul_one]
    norm_cast
  have hn : |1 - ‖z‖| ≤ ‖z - u‖ := by
    rw [← hu, abs_sub_comm]
    exact abs_norm_sub_norm_le z u
  have ht := dist_triangle (hkotUnitPhase z) z u
  simp only [dist_eq_norm] at ht
  rw [hmove] at ht
  linarith

/-- A finite collection of normalized phase corrections gives a unitary diagonal. -/
theorem hkot_phase_diagonal_unitary {D : ℕ} (estimate : Fin D → ℂ) :
    diagonal (fun j => hkotUnitPhase (estimate j)) ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  apply diagonal_mem_unitary.mpr
  apply Pi.mem_unitary_iff.mpr
  intro j
  have hz : star (hkotUnitPhase (estimate j)) * hkotUnitPhase (estimate j) = 1 := by
    rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hkot_unit_phase_norm]
    norm_num
  exact ⟨hz, (mul_comm _ _).trans hz⟩

/-- Rounding and applying the estimated diagonal phase correction produces a genuine unitary.
If the columns are known within ε up to their true phases and each relative phase estimate
has error at most δ, then the rounded unitary differs from the aligned oracle by ε+2δ. -/
theorem hkot_column_phase_rounding {D : ℕ} (Z V : Matrix (Fin D) (Fin D) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (truePhase estimate : Fin D → ℂ) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (htrue : ∀ j, ‖truePhase j‖ = 1) (hrelative : ∀ j, ‖estimate j - truePhase j‖ ≤ δ)
    (hcol : ‖Z * diagonal truePhase - V‖ ≤ ε) :
    let R := diagonal (fun j => hkotUnitPhase (estimate j))
    V * Rᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ ∧ ‖Z - V * Rᴴ‖ ≤ ε + 2 * δ := by
  let R := diagonal (fun j => hkotUnitPhase (estimate j))
  have hR : R ∈ Matrix.unitaryGroup (Fin D) ℂ := hkot_phase_diagonal_unitary estimate
  have hRstar : Rᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hR
  refine ⟨mul_mem hV hRstar, ?_⟩
  have hRleft : Rᴴ * R = 1 := by simpa only [Matrix.star_eq_conjTranspose] using hR.1
  have hdiagonal : ‖R - diagonal truePhase‖ ≤ 2 * δ := by
    change ‖diagonal (fun j => hkotUnitPhase (estimate j)) - diagonal truePhase‖ ≤ 2 * δ
    rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * δ)).mpr
    intro j
    exact (hkot_unit_phase_error (estimate j) (truePhase j) (htrue j)).trans
      (mul_le_mul_of_nonneg_left (hrelative j) (by norm_num))
  have hnorm :
      ‖Z - V * Rᴴ‖ = ‖Z * R - V‖ := by
    rw [← CStarRing.norm_mul_mem_unitary (Z - V * Rᴴ) hR, sub_mul, mul_assoc V, hRleft, mul_one]
  rw [hnorm]
  calc
    _ ≤ ‖Z * R - Z * diagonal truePhase‖ + ‖Z * diagonal truePhase - V‖ := by
      simpa only [dist_eq_norm] using dist_triangle (Z * R) (Z * diagonal truePhase) V
    _ ≤ 2 * δ + ε := by
      rw [← mul_sub, CStarRing.norm_mem_unitary_mul _ hZ]
      exact add_le_add hdiagonal hcol
    _ = _ := add_comm _ _

end Qatlib.Papers.AmpInvReqTang26.Reductions
