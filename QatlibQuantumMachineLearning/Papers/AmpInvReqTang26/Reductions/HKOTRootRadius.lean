/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTSpectralRoot
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# A radius bound for the spectral root

The update in Algorithm 1 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
uses roots of estimates near the identity. Their root radius is proportional
to the estimate radius divided by the power. The same estimate for scalar
phases permits the alignment in the analysis of an actual unitary update.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- On the principal interval, the size of the signed angle is at most twice its chord. -/
private theorem angle_abs_le_two_chord (x : ℝ) (hx : |x| ≤ Real.pi) :
    |x| ≤ 2 * ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ := by
  have hhalf : |x / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hs := Real.mul_abs_le_abs_sin hhalf
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  have hangle : |x| ≤ Real.pi * |Real.sin (x / 2)| := calc
    _ = Real.pi * (2 / Real.pi * (|x| / 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hangle.trans (by
    have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (Real.sin (x / 2)))
    linarith only [hpi])

/-- A norm-one scalar has an exact pth root whose distance to one is at most twice the
original distance divided by p. -/
theorem unit_phase_root_radius (z : ℂ) (hz : ‖z‖ = 1) (p : ℕ) (hp : 0 < p) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ t ^ p = z ∧ ‖t - 1‖ ≤ (2 / (p : ℝ)) * ‖z - 1‖ := by
  let x := Complex.arg z
  let θ := x / (p : ℝ)
  let t := Complex.exp (Complex.I * (θ : ℂ))
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have harg : Complex.exp (Complex.I * (x : ℂ)) = z := by
    simpa only [x, hz, Complex.ofReal_one, one_mul, mul_comm Complex.I] using
      Complex.norm_mul_exp_arg_mul_I z
  refine ⟨t, ?_, ?_, ?_⟩
  · simpa only [t, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I θ
  · change Complex.exp (Complex.I * (θ : ℂ)) ^ p = z
    rw [← Complex.exp_nat_mul]
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    convert harg using 2
    push_cast [θ]
    field_simp [hpC]
  · calc
      _ ≤ |θ| := by simpa only [t, Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ))
      _ ≤ _ := by
        change |x / (p : ℝ)| ≤ (2 / (p : ℝ)) * ‖z - 1‖
        rw [abs_div, abs_of_pos hpR, div_mul_eq_mul_div]
        have hx := angle_abs_le_two_chord x (Complex.abs_arg_le_pi z)
        rw [harg] at hx
        exact div_le_div_of_nonneg_right hx hpR.le

/-- Every unitary estimate has a spectral root with the global radius π/p and the
sharper local radius 2‖U−I‖/p. This uses the principal eigenangles of the selected root. -/
theorem hkot_spectral_root_radius {D : ℕ} (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (p : ℕ) (hp : 0 < p) :
    ∃ R : Matrix (Fin D) (Fin D) ℂ, R ∈ Matrix.unitaryGroup (Fin D) ℂ ∧ R ^ p = U ∧
      ‖R - 1‖ ≤ Real.pi / (p : ℝ) ∧ ‖R - 1‖ ≤ (2 / (p : ℝ)) * ‖U - 1‖ := by
  obtain ⟨R, E, angles, hR, hE, heq, hθ, hpow, hglobal⟩ := hkot_spectral_root U hU hp
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  let g (j : Fin D) := Complex.exp (Complex.I * (angles j : ℂ))
  let u : unitary (Matrix (Fin D) (Fin D) ℂ) := ⟨E, hE⟩
  let conj := Unitary.conjStarAlgAut ℂ (Matrix (Fin D) (Fin D) ℂ) u
  have hconj (A : Matrix (Fin D) (Fin D) ℂ) : conj A = E * A * Eᴴ := by
    simp only [conj, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rfl
  have hEh : Eᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hE
  have hnorm (A : Matrix (Fin D) (Fin D) ℂ) : ‖conj A‖ = ‖A‖ := by
    rw [hconj, CStarRing.norm_mul_mem_unitary _ hEh, CStarRing.norm_mem_unitary_mul _ hE]
  have hRep : R = conj (diagonal g) := by rw [hconj, heq]
  have hURep : U = conj (diagonal (g ^ p)) := by
    rw [← hpow, hRep, ← map_pow, Matrix.diagonal_pow]
  have hnormU : ‖U - 1‖ = ‖fun j => (g j) ^ p - 1‖ := by
    rw [hURep, ← map_one conj, ← map_sub, hnorm, ← Matrix.diagonal_one, Matrix.diagonal_sub,
      Matrix.l2_opNorm_diagonal]
    rfl
  have hnormR : ‖R - 1‖ = ‖fun j => g j - 1‖ := by
    rw [hRep, ← map_one conj, ← map_sub, hnorm, ← Matrix.diagonal_one, Matrix.diagonal_sub,
      Matrix.l2_opNorm_diagonal]
  refine ⟨R, hR, hpow, hglobal, ?_⟩
  rw [hnormR]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j => ?_)
  change ‖g j - 1‖ ≤ _
  have hr : ‖g j - 1‖ ≤ |angles j| := by
    simpa only [g, Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := angles j))
  have hscaled : |(p : ℝ) * angles j| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos hpR]
    exact (le_div_iff₀ hpR).mp (hθ j) |>.trans_eq' (mul_comm _ _)
  have hroot : Complex.exp (Complex.I * (((p : ℝ) * angles j : ℝ) : ℂ)) = (g j) ^ p := by
    change _ = Complex.exp (Complex.I * (angles j : ℂ)) ^ p
    push_cast
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hchord := angle_abs_le_two_chord _ hscaled
  rw [hroot, abs_mul, abs_of_pos hpR] at hchord
  have hentry : ‖(g j) ^ p - 1‖ ≤ ‖U - 1‖ := by
    rw [hnormU]
    exact norm_le_pi_norm (fun i : Fin D => (g i) ^ p - 1) j
  calc
    _ ≤ |angles j| := hr
    _ ≤ (2 * ‖(g j) ^ p - 1‖) / (p : ℝ) :=
      (le_div_iff₀ hpR).2 (by simpa only [mul_comm] using hchord)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hentry (by norm_num)) hpR.le

end Qatlib.Papers.AmpInvReqTang26.Reductions
