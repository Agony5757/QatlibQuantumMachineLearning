module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open scoped Matrix

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The density matrix of a pure vector in a finite computational basis. -/
@[expose] def pureDensity (χ : N → ℂ) : Matrix N N ℂ := Matrix.vecMulVec χ (star χ)

/-- The derivative of an evolved pure state for the Hermitian-generator
commutator convention used in the variance calculation. -/
@[expose] noncomputable def densityTangent (G P : Matrix N N ℂ) : Matrix N N ℂ :=
  (-Complex.I) • (G * P - P * G)

/-- The trace of the squared density tangent equals twice the centered
second moment of the generator in the pure state. This is the
pure-state contraction used in the variance formula of Theorem 2. -/
theorem trace_tangent_square (G : Matrix N N ℂ) (χ : N → ℂ)
    (hχ : star χ ⬝ᵥ χ = 1) :
    ((densityTangent G (pureDensity χ)) ^ 2).trace =
      2 * (((pureDensity χ * G ^ 2).trace) - ((pureDensity χ * G).trace) ^ 2) := by
  let P := pureDensity χ
  have hP : P * P = P := by
    change Matrix.vecMulVec χ (star χ) * Matrix.vecMulVec χ (star χ) = P
    rw [Matrix.vecMulVec_mul_vecMulVec, hχ, one_smul]
    rfl
  have hPGP : P * G * P = (P * G).trace • P := by
    change Matrix.vecMulVec χ (star χ) * G * Matrix.vecMulVec χ (star χ) =
      (Matrix.vecMulVec χ (star χ) * G).trace • Matrix.vecMulVec χ (star χ)
    rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    exact Matrix.vecMulVec_smul (χ ⬝ᵥ (star χ ᵥ* G)) χ (star χ)
  have hmid : (G * P * (G * P)).trace = (P * G).trace ^ 2 := by
    rw [show G * P * (G * P) = G * (P * G * P) by noncomm_ring,
      hPGP, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm G P, smul_eq_mul, pow_two]
  have hmid' : (P * G * (P * G)).trace = (P * G).trace ^ 2 := by
    calc
      _ = (P * (G * P * G)).trace := by simp only [mul_assoc]
      _ = ((G * P * G) * P).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simpa only [mul_assoc] using hmid
  have hh : (G * P * (P * G)).trace = (P * G ^ 2).trace := by
    rw [show G * P * (P * G) = G * (P * P) * G by simp only [mul_assoc], hP,
      Matrix.trace_mul_cycle G P G, Matrix.trace_mul_comm (G * G) P, pow_two]
  have hh' : (P * G * (G * P)).trace = (P * G ^ 2).trace := by
    rw [show P * G * (G * P) = P * (G ^ 2) * P by simp only [pow_two,mul_assoc],
      Matrix.trace_mul_cycle P (G ^ 2) P, hP]
  change ((densityTangent G P)^2).trace = 2 * ((P * G ^ 2).trace - (P * G).trace ^ 2)
  rw [densityTangent, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I,
    Matrix.trace_smul, smul_eq_mul, sub_mul, mul_sub, mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, hmid, hmid', hh, hh']
  ring

omit [DecidableEq N] in
/-- The commutator tangent preserves trace, as required in the
second-moment contraction against a randomized observable. -/
theorem trace_tangent_zero (G P : Matrix N N ℂ) : (densityTangent G P).trace = 0 := by
  rw [densityTangent, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm G P, sub_self, smul_zero]

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
