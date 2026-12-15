module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliBasis
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parseval identity for real Pauli overlaps

The squared real trace overlaps of a Hermitian matrix with the Pauli basis
sum to its squared Hilbert–Schmidt norm times the register dimension.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibQuantumMachineLearning.Concepts.PauliOverlap

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis
open scoped BigOperators

noncomputable section
@[expose] public section

private theorem trace_pauli_mul_ofReal {n : ℕ} (A : Matrix (Reg n) (Reg n) ℂ)
    (hA : A.IsHermitian) (a : Fin n → Fin 4) :
    (↑(trace (pauliWord a * A)).re : ℂ) = trace (pauliWord a * A) := by
  have h : star (trace (pauliWord a * A)) = trace (pauliWord a * A) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA, word_adjoint, trace_mul_comm]
  have him := congrArg Complex.im h
  change -(trace (pauliWord a * A)).im = (trace (pauliWord a * A)).im at him
  apply Complex.ext
  · exact Complex.ofReal_re _
  · simp only [Complex.ofReal_im]
    linarith

/-- For a Hermitian register matrix, the sum of squared real Pauli trace overlaps
is the register dimension times its squared Hilbert–Schmidt norm. -/
theorem sum_sq_pauli_overlaps {n : ℕ} (A : Matrix (Reg n) (Reg n) ℂ)
    (hA : A.IsHermitian) :
    (∑ a : Fin n → Fin 4, (trace (pauliWord a * A)).re ^ 2) =
      (2 : ℝ) ^ n * (trace (A * A)).re := by
  have htrace :
      trace (A * A) = ∑ a : Fin n → Fin 4,
        ((1 / 2 : ℂ) ^ n * trace (pauliWord a * A)) * trace (pauliWord a * A) := by
    conv_lhs => rw [show A * A = A * (∑ a, pauliCoefficient A a • pauliWord a) from
      congrArg (A * ·) (word_expansion A)]
    simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul,
      pauliCoefficient, trace_mul_comm A]
  have hterm (a : Fin n → Fin 4) :
      (((1 / 2 : ℂ) ^ n * trace (pauliWord a * A)) * trace (pauliWord a * A)).re =
        (1 / 2 : ℝ) ^ n * (trace (pauliWord a * A)).re ^ 2 := by
    let r := (trace (pauliWord a * A)).re
    change (_ : ℂ).re = (1 / 2 : ℝ) ^ n * r ^ 2
    conv_lhs => rw [← trace_pauli_mul_ofReal A hA a]
    change ((((1 / 2 : ℂ) ^ n * (r : ℂ)) * (r : ℂ)) : ℂ).re = _
    have hc : (↑((1 / 2 : ℝ) ^ n * r ^ 2) : ℂ) = ((1 / 2 : ℂ) ^ n * r) * r := by
      push_cast
      ring
    rw [← hc, Complex.ofReal_re]
  have h := congrArg Complex.re htrace
  simp only [Complex.re_sum, hterm, ← Finset.mul_sum] at h
  rw [h, ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]

end
end
end QatlibQuantumMachineLearning.Concepts.PauliOverlap
