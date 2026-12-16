/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Cross-ensemble swap counterexample

The replacement of a first-coordinate permutation by the identity in
[PurifyLearn24], Eq. (C19), does not follow from symmetry of the second
coordinates. For the product effects projecting on `|00⟩` and `|11⟩`,
the nonidentity first-coordinate term vanishes while the alleged
replacement has value one. These effects are available even without a
quantum memory. This calculation concerns the displayed equality.
-/

set_option autoImplicit false

open Matrix

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- The first and second copies of two qubit-pair effects, grouped by
measurement round. -/
abbrev CrossPairs := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- Exchange the two first-ensemble coordinates in the pair effects. -/
def crossSwapU : Matrix CrossPairs CrossPairs ℂ :=
  fun p q => if q = ((p.2.1, p.1.2), (p.1.1, p.2.2)) then 1 else 0

/-- Exchange the two second-ensemble coordinates in the pair effects. -/
def crossSwapV : Matrix CrossPairs CrossPairs ℂ :=
  fun p q => if q = ((p.1.1, p.2.2), (p.2.1, p.1.2)) then 1 else 0

/-- The product of the `|00⟩` and `|11⟩` rank-one computational-basis effects. -/
def crossBasisPair : Matrix CrossPairs CrossPairs ℂ :=
  Matrix.single ((0, 0), (1, 1)) ((0, 0), (1, 1)) 1

/-- For the nonidentity first swap, the contribution is zero. Replacing
that swap by the identity changes the contribution to one. -/
theorem cross_swap_term :
    (crossBasisPair * (crossSwapU * (1 + crossSwapV))).trace = 0 ∧
      (crossBasisPair * (1 + crossSwapV)).trace = 1 := by
  constructor
  · rw [crossBasisPair, Matrix.trace_single_mul]
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, crossSwapU,
      crossSwapV, Matrix.add_apply, Matrix.one_apply]
  · rw [crossBasisPair, Matrix.trace_single_mul]
    norm_num [crossSwapV, Matrix.add_apply, Matrix.one_apply]

/-- The sum over both first-ensemble permutations in Eq. (C19) also
changes when both are replaced by the identity. -/
theorem cross_swap_eq_false :
    (crossBasisPair * ((1 + crossSwapU) * (1 + crossSwapV))).trace ≠
      2 * (crossBasisPair * (1 + crossSwapV)).trace := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.trace_add,
    cross_swap_term.1, cross_swap_term.2]
  norm_num

end Qatlib.Papers.PurifyLearn24.MainResults
