/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The support and kernel terms in spectral quantum Fisher information

[PurifyLearn24], Eq. (2) includes pairs with exactly one zero eigenvalue.
The filtered cross observable in Eq. (3) only determines the
positive-eigenvalue pairs. A single-copy second moment restores the
contribution involving the kernel without dividing by a zero eigenvalue.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The spectral quantum Fisher information in Eq. (2), with the zero-over-zero
term set to zero. `O` is expressed in the density's eigenbasis. -/
noncomputable def fisherInfo (p : I → ℝ) (O : Matrix I I ℂ) : ℝ :=
  2 * ∑ i, ∑ j, ((p i - p j) ^ 2 / (p i + p j)) * Complex.normSq (O i j)

/-- The correction to the second moment involves only pairs of nonzero
eigenvalues, because either zero eigenvalue sets the numerator to zero. -/
noncomputable def fisherOverlap (p : I → ℝ) (O : Matrix I I ℂ) : ℝ :=
  ∑ i, ∑ j, (p i * p j / (p i + p j)) * Complex.normSq (O i j)

private theorem spectral_ratio {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) ^ 2 / (x + y) = x + y - 4 * (x * y / (x + y)) := by
  by_cases h : x + y = 0
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx', hy']
  · field_simp
    ring

/-- The full QFI equals four times the single-copy second moment minus the
weighted support-overlap term. This form is valid on singular density matrices. -/
theorem fisher_kernel (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (O : Matrix I I ℂ) (hO : O.IsHermitian) :
    fisherInfo p O =
      4 * ((Matrix.diagonal (fun i => (p i : ℂ)) * O ^ 2).trace).re -
        8 * fisherOverlap p O := by
  have hadj (i j : I) : O j i = (starRingEnd ℂ) (O i j) := by
    simpa only [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hO.eq j) i |>.symm
  have hsym : (∑ i, ∑ j, p j * Complex.normSq (O i j)) =
      ∑ i, ∑ j, p i * Complex.normSq (O i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hadj i j, Complex.normSq_conj]
  have hdiag (i : I) : (O ^ 2) i i = ∑ j, (Complex.normSq (O i j) : ℂ) := by
    rw [pow_two, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [hadj i j, Complex.mul_conj]
  have hsecond :
      ((Matrix.diagonal (fun i => (p i : ℂ)) * O ^ 2).trace).re =
        ∑ i, ∑ j, p i * Complex.normSq (O i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hdiag,
      ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum]
  rw [hsecond, fisherInfo, fisherOverlap]
  simp_rw [spectral_ratio (hp _) (hp _), sub_mul, add_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsym]
  simp only [← Finset.mul_sum]
  ring

/-- For a pure qubit and the bit-flip observable, the full spectral QFI is
four, whereas summing only positive-eigenvalue pairs gives zero. -/
theorem fisher_rank_one :
    let p : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let O : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = j then 0 else 1
    fisherInfo p O = 4 ∧
      (2 * ∑ i, ∑ j, if p i = 0 ∨ p j = 0 then 0 else
        ((p i - p j) ^ 2 / (p i + p j)) * Complex.normSq (O i j)) = 0 := by
  norm_num [fisherInfo, Fin.sum_univ_two]

end Qatlib.Papers.PurifyLearn24.MainResults
