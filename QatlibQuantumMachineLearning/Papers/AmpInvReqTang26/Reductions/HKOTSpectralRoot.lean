/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Finding.WalkFind.WalkSpectrum.NormalSpectralPerturbationQuan
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Bounded unitary roots for tomography updates

[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v1),
Algorithm 1, takes a spectral root at each stage. Choosing eigenangles in
the interval `(-π, π]` gives an exact unitary root with bounded displacement
for any unitary estimate, including the exceptional spectrum discussed in
footnote 8. The angle choice on successful estimates and the local
projective stability estimate are separate from the root existence here.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.WalkFind.WalkSpectrum

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- Each unitary has an exact positive integer root with eigenangles of magnitude at most
π/p, and therefore operator norm displacement at most π/p. -/
theorem hkot_spectral_root {D : ℕ} (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) {p : ℕ} (hp : 0 < p) :
    ∃ (R E : Matrix (Fin D) (Fin D) ℂ) (angles : Fin D → ℝ),
      R ∈ Matrix.unitaryGroup (Fin D) ℂ ∧ E ∈ Matrix.unitaryGroup (Fin D) ℂ ∧
      R = E * diagonal (fun j => Complex.exp (Complex.I * (angles j : ℂ))) * Eᴴ ∧
      (∀ j, |angles j| ≤ Real.pi / (p : ℝ)) ∧ R ^ p = U ∧ ‖R - 1‖ ≤ Real.pi / (p : ℝ) := by
  have hUL : Uᴴ * U = 1 := by simpa only [Matrix.star_eq_conjTranspose] using hU.1
  have hUR : U * Uᴴ = 1 := by simpa only [Matrix.star_eq_conjTranspose] using hU.2
  obtain ⟨E, μ, hE, hDiag⟩ := normal_matrix_eigenbasis D U (hUL.trans hUR.symm)
  have hEL : Eᴴ * E = 1 := by simpa only [Matrix.star_eq_conjTranspose] using hE.1
  have hER : E * Eᴴ = 1 := by simpa only [Matrix.star_eq_conjTranspose] using hE.2
  have hEh : Eᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hE
  have hD : diagonal μ = Eᴴ * U * E := by
    calc
      diagonal μ = (Eᴴ * E) * diagonal μ := by rw [hEL, one_mul]
      _ = Eᴴ * (U * E) := by rw [mul_assoc, ← hDiag]
      _ = _ := by rw [mul_assoc]
  have hDunit : diagonal μ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [hD]
    exact mul_mem (mul_mem hEh hU) hE
  have hμ (j : Fin D) : ‖μ j‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Pi.mem_unitary_iff.mp (diagonal_mem_unitary.mp hDunit) j)
  let θ (j : Fin D) := Complex.arg (μ j) / (p : ℝ)
  let g (j : Fin D) := Complex.exp (Complex.I * (θ j : ℂ))
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hθ (j : Fin D) : |θ j| ≤ Real.pi / (p : ℝ) := by
    simpa [θ, abs_div, abs_of_pos hpR] using
      div_le_div_of_nonneg_right (Complex.abs_arg_le_pi (μ j)) hpR.le
  have hg (j : Fin D) : ‖g j‖ = 1 := by
    simpa only [g, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I (θ j)
  have hG : diagonal g ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    apply diagonal_mem_unitary.mpr
    apply Pi.mem_unitary_iff.mpr
    intro j
    have h : star (g j) * g j = 1 := by
      rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hg j]
      norm_num
    exact ⟨h, (mul_comm _ _).trans h⟩
  let R := E * diagonal g * Eᴴ
  have hR : R ∈ Matrix.unitaryGroup (Fin D) ℂ := mul_mem (mul_mem hE hG) hEh
  have hconj (A B : Matrix (Fin D) (Fin D) ℂ) :
      (E * A * Eᴴ) * (E * B * Eᴴ) = E * (A * B) * Eᴴ := by
    calc
      _ = E * A * (Eᴴ * E) * B * Eᴴ := by noncomm_ring
      _ = _ := by rw [hEL, mul_one, mul_assoc E A B]
  have hpow (k : ℕ) : R ^ k = E * (diagonal g) ^ k * Eᴴ := by
    induction k with
    | zero => simp [hER]
    | succ k ih =>
      rw [pow_succ R, ih, show R = E * diagonal g * Eᴴ from rfl, hconj, pow_succ]
  have hgpow (j : Fin D) : g j ^ p = μ j := by
    change Complex.exp (Complex.I * (θ j : ℂ)) ^ p = μ j
    rw [← Complex.exp_nat_mul]
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have harg : (p : ℂ) * (Complex.I * (θ j : ℂ)) = Complex.arg (μ j) * Complex.I := by
      push_cast [θ]
      field_simp [hpC]
    rw [harg]
    simpa only [hμ j, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (μ j)
  have hpowU : R ^ p = U := by
    rw [hpow, Matrix.diagonal_pow, show g ^ p = μ by funext j; exact hgpow j, ← hDiag,
      mul_assoc, hER, mul_one]
  have hnorm : ‖R - 1‖ ≤ Real.pi / (p : ℝ) := by
    have htransport : R - 1 = E * (diagonal g - 1) * Eᴴ := by
      dsimp only [R]
      rw [mul_sub, sub_mul, mul_one, hER]
    rw [htransport, CStarRing.norm_mul_mem_unitary _ hEh, CStarRing.norm_mem_unitary_mul _ hE,
      ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (div_nonneg Real.pi_pos.le hpR.le)).2 fun j =>
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ j)).trans
        (by simpa only [Real.norm_eq_abs] using hθ j)
  exact ⟨R, E, θ, hR, hE, rfl, hθ, hpowU, hnorm⟩

/-- The physical known-gate update by a root changes the estimate in operator norm
by at most the root displacement. -/
theorem hkot_root_update_operator {D : ℕ} (R V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    ‖R * V - V‖ = ‖R - 1‖ := by
  rw [show R * V - V = (R - 1) * V by rw [sub_mul, one_mul],
    CStarRing.norm_mul_mem_unitary _ hV]

end Qatlib.Papers.AmpInvReqTang26.Reductions
