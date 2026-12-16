/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SolovayKitaev05.MainResults.HermitianDecomposition.GeneralDecomposition
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTForwardPower

@[expose] public section

/-!
# The actual Fourier pre-rotation and the two oracle inputs

Proposition 2.3 of [Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
runs the column learner on the original oracle and on the oracle preceded
by the inverse discrete Fourier transform. Each shot uses one forward
query on the original register in either experiment.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.SolovayKitaev05.MainResults.HermitianDecomposition
  (fourierMat fourierMat_orth fourierMat_orth' fourierMat_entry_norm)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The negative-exponent normalized discrete Fourier matrix on the original register. -/
def hkotFourier (D : ℕ) [NeZero D] : Matrix (Fin D) (Fin D) ℂ :=
  (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) •
    (fourierMat (d := D)).submatrix (ZMod.finEquiv D) (ZMod.finEquiv D)

/-- The defined Fourier matrix is unitary in the original register dimension. -/
theorem hkot_fourier_unitary (D : ℕ) [NeZero D] :
    hkotFourier D ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  let e := (ZMod.finEquiv D).toEquiv
  let M := (fourierMat (d := D)).submatrix e e
  let a := (Real.sqrt (D : ℝ))⁻¹
  have ha : (a : ℂ) * (a : ℂ) * (D : ℂ) = 1 := by
    have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
    have h : a * a * (D : ℝ) = 1 := by
      calc
        _ = ((Real.sqrt (D : ℝ)) ^ 2)⁻¹ * D := by dsimp only [a]; rw [← inv_pow, pow_two]
        _ = 1 := by rw [Real.sq_sqrt (by positivity), inv_mul_cancel₀ hD]
    exact_mod_cast h
  have hleft : Mᴴ * M = (D : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    dsimp only [M]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, fourierMat_orth]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  have hright : M * Mᴴ = (D : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
    dsimp only [M]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, fourierMat_orth']
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  have hconj : star (a : ℂ) = (a : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  constructor
  · rw [Matrix.star_eq_conjTranspose]
    change (((a : ℂ) • M)ᴴ * ((a : ℂ) • M)) = 1
    rw [Matrix.conjTranspose_smul, hconj, smul_mul_assoc, mul_smul_comm,
      hleft, smul_smul, smul_smul, ha, one_smul]
  · rw [Matrix.star_eq_conjTranspose]
    change ((a : ℂ) • M) * (((a : ℂ) • M)ᴴ) = 1
    rw [Matrix.conjTranspose_smul, hconj, smul_mul_assoc, mul_smul_comm,
      hright, smul_smul, smul_smul, ha, one_smul]

/-- Each actual Fourier entry has modulus the inverse square root of the dimension. -/
theorem hkot_fourier_flat (D : ℕ) [NeZero D] (i j : Fin D) :
    ‖hkotFourier D i j‖ = (Real.sqrt (D : ℝ))⁻¹ := by
  change ‖(((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * fourierMat (d := D) (ZMod.finEquiv D i) (ZMod.finEquiv D j)‖ = _
  rw [norm_mul, fourierMat_entry_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The matrix for the second column experiment is the real effective oracle,
implemented by a known inverse Fourier gate followed by one forward call. -/
theorem hkot_second_input_word (Z F : Mat) (hF : F ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (i : Fin D) :
    IsUnitaryCircuit (hkotPowerWord Fᴴ 1) ∧ QueryCount (hkotPowerWord Fᴴ 1) = 1 ∧
      Run Z (hkotPowerWord Fᴴ 1) (Ket i) = fun a => (Z * Fᴴ) a i := by
  have hFh : Fᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hF
  refine ⟨hkot_power_unitary hFh 1, hkot_power_count Fᴴ 1, ?_⟩
  rw [hkot_power_run, pow_one]
  exact funext (fun a => applyGate_eq_mulVec_ket (Z * Fᴴ) i a)

/-- The two observational experiments use the columns of the original oracle and of
the Fourier-pre-rotated oracle respectively, under every actual retained Haar basis. -/
theorem hkot_two_input_shot (Z F H : Mat) (hF : F ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (i b : Fin D) :
    BornProb (ApplyGate H (Run Z ([.query] : Circuit (Fin D)) (Ket i))) b =
      BornProb (ApplyGate H (fun a => Z a i)) b ∧
    BornProb (ApplyGate H (Run Z (hkotPowerWord Fᴴ 1) (Ket i))) b =
      BornProb (ApplyGate H (fun a => (Z * Fᴴ) a i)) b := by
  constructor
  · rw [run_query, run_nil]
    rw [show ApplyGate Z (Ket i) = (fun a => Z a i) from
      funext (fun a => applyGate_eq_mulVec_ket Z i a)]
  · rw [(hkot_second_input_word Z F hF i).2.2]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
