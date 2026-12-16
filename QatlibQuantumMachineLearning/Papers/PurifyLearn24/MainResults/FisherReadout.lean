/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PrincipalReadout
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Off-diagonal readout from a purification

[PurifyLearn24], Observation 4 inserts a rank-one cross operator on the
small subsystem. Eq. (4) then replaces its two-copy Hermitian combination
by the sum of two tensor powers of individually Hermitian operators.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

/-- Observation 4 of [PurifyLearn24] for two Schmidt pairs. The filtered
operator contains the product of the two Schmidt amplitudes. -/
theorem schmidt_cross (ψ : Matrix A B ℂ) (u u' : A → ℂ) (v v' : B → ℂ)
    {z z' : ℝ} (hz : 0 ≤ z)
    (hv : (ψ *ᵥ fun b => star (v b)) = (Real.sqrt z : ℂ) • u)
    (hv' : (ψ *ᵥ fun b => star (v' b)) = (Real.sqrt z' : ℂ) • u') :
    traceSecond (pureState ψ *
      ((1 : Matrix A A ℂ) ⊗ₖ Matrix.vecMulVec v (fun b => star (v' b)))) =
      (Real.sqrt (z * z') : ℂ) • Matrix.vecMulVec u' (fun a => star (u a)) := by
  rw [cross_trace, hv, hv', Real.sqrt_mul hz, Complex.ofReal_mul]
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  ring

omit [Fintype B] in
/-- The real-part and imaginary-part measurements in [PurifyLearn24], Eq. (4)
map a small-register cross operator to two Hermitian matrices. -/
theorem fisher_hermitian (X : Matrix B B ℂ) :
    Matrix.IsHermitian (X + Xᴴ) ∧ Matrix.IsHermitian ((Complex.I : ℂ) • X + ((Complex.I : ℂ) • X)ᴴ) := by
  have h (T : Matrix B B ℂ) : Matrix.IsHermitian (T + Tᴴ) := by
    show (T + Tᴴ)ᴴ = T + Tᴴ
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  exact ⟨h _, h _⟩

omit [Fintype B] in
/-- The two-copy observable in [PurifyLearn24], Eq. (4) splits into a sum of
two tensor powers, with only the two Hermitian single-register operators. -/
theorem fisher_split (X : Matrix B B ℂ) :
    X ⊗ₖ Xᴴ + Xᴴ ⊗ₖ X =
      (2 : ℂ)⁻¹ • ((X + Xᴴ) ⊗ₖ (X + Xᴴ) +
        ((Complex.I : ℂ) • X + ((Complex.I : ℂ) • X)ᴴ) ⊗ₖ
          ((Complex.I : ℂ) • X + ((Complex.I : ℂ) • X)ᴴ)) := by
  rw [Matrix.conjTranspose_smul]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
    smul_eq_mul, Complex.star_def, Complex.conj_I]
  linear_combination -((2 : ℂ)⁻¹ * (X i k - Xᴴ i k) * (X j l - Xᴴ j l)) * Complex.I_mul_I

end Qatlib.Papers.PurifyLearn24.MainResults
