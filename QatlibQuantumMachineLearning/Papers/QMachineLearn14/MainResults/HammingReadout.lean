/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.TensorRegisters.SwapReadout
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hamming-distance phase readout

The routine described in [Schuld, Sinayskiy and Petruccione, Section 3.1](https://arxiv.org/abs/1409.3097v1)
applies XOR and NOT to the data register, counts its zero positions with the
diagonal Hamiltonian, and reads the induced phase with a Hadamard. The raw
ancilla amplitudes are cosine and minus imaginary sine with the stated
exponential sign convention. A phase of `i` on the one branch gives the
displayed real sine; the Born weights are unchanged.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Qatlib.Foundations.TensorRegisters.SwapReadout

namespace Qatlib.Papers.QMachineLearn14.MainResults.HammingReadout

/-- Applying bitwise XOR from the first register, followed by NOT on
the second register. -/
def equalityMask {n : ℕ} (a b : Fin n → Bool) : Fin n → Bool :=
  fun j => !(a j ^^ b j)

/-- The XOR and NOT rewrite is a reversible update of the second register. -/
theorem equality_mask_involutive {n : ℕ} (a b : Fin n → Bool) :
    equalityMask a (equalityMask a b) = b := by
  funext j
  unfold equalityMask
  cases a j <;> cases b j <;> decide

/-- A zero in the rewritten second register denotes a mismatch. -/
theorem equality_mask_zero_iff {n : ℕ} (a b : Fin n → Bool) (j : Fin n) :
    equalityMask a b j = false ↔ a j ≠ b j := by
  unfold equalityMask
  cases a j <;> cases b j <;> decide

/-- The diagonal sum of zero-projectors has eigenvalue equal to the
Hamming distance on the rewritten register. -/
theorem diagonal_energy_eq_hamming {n : ℕ} (a b : Fin n → Bool) :
    (∑ j : Fin n, if equalityMask a b j = false then (1 : ℝ) else 0) =
      (hammingDist a b : ℝ) := by
  classical
  simp_rw [equality_mask_zero_iff]
  rw [← Finset.sum_filter]
  simp [hammingDist]

/-- The phase angle obtained from the summed mismatch energy. -/
def distanceAngle {n : ℕ} (a b : Fin n → Bool) : ℝ :=
  Real.pi / (2 * (n : ℝ)) * hammingDist a b

/-- A Hadamard on a single ancilla, expressed in the computational basis. -/
def ancillaHadamard (v : Bool → ℂ) (b : Bool) : ℂ :=
  (had *ᵥ v) b

private theorem hadamard_apply (v : Bool → ℂ) (b : Bool) :
    ancillaHadamard v b = r * (if b then v false - v true else v false + v true) := by
  cases b <;>
    simp [ancillaHadamard, had, Matrix.mulVec, dotProduct] <;> ring

/-- The plus-state components after applying the diagonal signed phase. -/
def phasedAncilla (θ : ℝ) (b : Bool) : ℂ :=
  r * Complex.exp ((↑(if b then θ else -θ) : ℂ) * Complex.I)

/-- The spectral action of the signed mismatch Hamiltonian on either
ancilla branch agrees with the phase used by the readout. -/
theorem diagonal_phase_action {n : ℕ} (a b : Fin n → Bool) (flag : Bool) :
    phasedAncilla (distanceAngle a b) flag =
      r * Complex.exp ((↑((if flag then (1 : ℝ) else -1) *
        (Real.pi / (2 * (n : ℝ)) *
          ∑ j : Fin n, if equalityMask a b j = false then (1 : ℝ) else 0)) : ℂ) * Complex.I) := by
  rw [diagonal_energy_eq_hamming]
  cases flag <;> simp [phasedAncilla, distanceAngle]

/-- The two possible ancilla amplitudes after the final Hadamard. -/
def readout (θ : ℝ) : Bool → ℂ := ancillaHadamard (phasedAncilla θ)

private theorem exp_imaginary (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The zero branch is the cosine of the encoded phase. -/
theorem readout_zero (θ : ℝ) : readout θ false = (Real.cos θ : ℂ) := by
  rw [readout, hadamard_apply]
  change r * (r * Complex.exp ((↑(-θ) : ℂ) * Complex.I) +
    r * Complex.exp ((θ : ℂ) * Complex.I)) = _
  rw [← mul_add, ← mul_assoc, r_mul_r, exp_imaginary, exp_imaginary]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- The unrephased one branch carries the sine with phase `-i`. -/
theorem readout_one (θ : ℝ) :
    readout θ true = -Complex.I * (Real.sin θ : ℂ) := by
  rw [readout, hadamard_apply]
  change r * (r * Complex.exp ((↑(-θ) : ℂ) * Complex.I) -
    r * Complex.exp ((θ : ℂ) * Complex.I)) = _
  rw [← mul_sub, ← mul_assoc, r_mul_r, exp_imaginary, exp_imaginary]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- Rephasing the one branch by the single-qubit phase gate yields the
real sine displayed in the survey. -/
theorem rephased_readout_one (θ : ℝ) :
    Complex.I * readout θ true = (Real.sin θ : ℂ) := by
  rw [readout_one, ← mul_assoc, mul_neg, Complex.I_mul_I]
  simp

/-- For a basis data pair with complex amplitude `w`, the ancilla-zero
weight is `|w|² cos²(π d_H/(2n))`. This also gives each basis pair's
contribution to a zero-ancilla measurement of a training superposition. -/
theorem hamming_zero_weight {n : ℕ} (a b : Fin n → Bool) (w : ℂ) :
    Complex.normSq (w * readout (distanceAngle a b) false) =
      Complex.normSq w * Real.cos (distanceAngle a b) ^ 2 := by
  rw [readout_zero, Complex.normSq_mul, Complex.normSq_ofReal, pow_two]

end Qatlib.Papers.QMachineLearn14.MainResults.HammingReadout
