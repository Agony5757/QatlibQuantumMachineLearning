module

public import Qatlib.Concepts.PauliClifford.PauliBasis
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared Pauli overlap of one conventional measurement effect

Appendix D.3.d of arXiv:2112.00778v1 averages squared Pauli overlaps to
control the variation of the transcript. The trace-one bound here also
applies to mixed normalized effects. The locked tensor Pauli expansion
supplies the algebraic identity.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibQuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool)
open scoped BigOperators ComplexOrder

noncomputable section
@[expose] public section

/-- The all-identity Pauli label on the register. -/
abbrev identityPauliLabel (n : ℕ) : Fin n → Fin 4 := fun _ => 0

/-- Pauli labels in the hard alternative, with the identity removed. -/
abbrev NonidentityPauli (n : ℕ) := {a : Fin n → Fin 4 // a ≠ identityPauliLabel n}

/-- The zero word in the locked Pauli basis is the identity on the register. -/
theorem pauliWord_identity (n : ℕ) : pauliWord (identityPauliLabel n) = 1 := by
  ext x y
  simp only [pauliWord, identityPauliLabel, pauliBool, Fin.val_zero, ite_true, Matrix.one_apply,
    Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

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

/-- A Hermitian matrix's quadratic trace is the sum of its squared eigenvalues. -/
theorem trace_square_eq_sum_eigenvalues_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (trace (A * A)).re = ∑ i, hA.eigenvalues i ^ 2 := by
  have hdiag (U : unitary (Matrix ι ι ℂ)) (B : Matrix ι ι ℂ) :
      (Unitary.conjStarAlgAut ℂ _ U B).trace = B.trace := by
    rw [Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  rw [← pow_two]
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, hdiag, diagonal_pow, trace_diagonal]
  simp [← Complex.ofReal_pow]

/-- The squared trace of a positive matrix bounds its quadratic trace. -/
theorem trace_mul_self_le_trace_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : (trace (A * A)).re ≤ (trace A).re ^ 2 := by
  have hs : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simp
  rw [trace_square_eq_sum_eigenvalues_sq A hA.isHermitian, hs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hA.eigenvalues_nonneg i

/-- The squared Pauli overlaps over the nonidentity alternatives sum to at most
`2^n - 1` for every positive effect after normalizing its trace to one. -/
theorem nonidentity_pauli_overlap_sum_le {n : ℕ} (A : Matrix (Reg n) (Reg n) ℂ)
    (hA : A.PosSemidef) (htrace : A.trace = 1) :
    (∑ a : NonidentityPauli n, (trace (pauliWord a.val * A)).re ^ 2) ≤ (2 : ℝ) ^ n - 1 := by
  classical
  let f (a : Fin n → Fin 4) := (trace (pauliWord a * A)).re ^ 2
  have hsplit : (∑ a : NonidentityPauli n, f a.val) + 1 = ∑ a, f a := by
    have he := Finset.sum_subtype (Finset.univ.erase (identityPauliLabel n))
      (p := fun a => a ≠ identityPauliLabel n) (F := inferInstance) (fun a => by simp) f
    have hzero : f (identityPauliLabel n) = 1 := by simp [f, pauliWord_identity, htrace]
    rw [← he, ← hzero]
    exact Finset.sum_erase_add _ f (Finset.mem_univ _)
  have htotal : (∑ a, f a) ≤ (2 : ℝ) ^ n := by
    change (∑ a, (trace (pauliWord a * A)).re ^ 2) ≤ _
    rw [sum_sq_pauli_overlaps A hA.isHermitian]
    have h := trace_mul_self_le_trace_sq A hA
    simp [htrace] at h
    exact mul_le_of_le_one_right (by positivity) h
  change (∑ a : NonidentityPauli n, f a.val) ≤ _
  linarith

end
end
end QatlibQuantumMachineLearning.Papers.LearningExperiments21
