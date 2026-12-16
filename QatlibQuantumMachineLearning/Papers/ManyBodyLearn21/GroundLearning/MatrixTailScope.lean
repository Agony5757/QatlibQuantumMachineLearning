/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Scope of the matrix Bernstein expression

[ManyBodyLearn21], Appendix A, Eq. (A10), states a bound for independent
random square matrices. The real, fair, signed shear has zero first and
second matrix moments and norm one for either sign. In dimension two the
failure event at threshold one has probability one, above the stated
bound. This example concerns the unqualified statement. The Pauli
snapshots in the application are Hermitian.

[Tropp's reference theorem](https://tropp.caltech.edu/papers/Tro11-User-Friendly-preprint.pdf#page=23)
assumes self-adjoint centered summands.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Qatlib.Papers.ManyBodyLearn21.GroundLearning

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Matrix.Norms.L2Operator

/-- A normalized off-diagonal matrix whose square vanishes. -/
def shear2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1

/-- The norm of each signed shear equals one. -/
theorem shear2_norm : ‖shear2‖ = 1 := by
  have h : shear2ᴴ * shear2 = Matrix.diagonal (fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0) := by
    rw [shear2, Matrix.conjTranspose_single]
    simp only [star_one, Matrix.single_mul_single_same]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.single, Matrix.diagonal]
  have hn : ‖Matrix.diagonal (fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0)‖ = 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro i
      fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0) 1
  have hn2 : ‖shear2‖ * ‖shear2‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h, hn]
  nlinarith [norm_nonneg shear2]

/-- The shear fails the Hermitian condition of the cited Bernstein theorem. -/
theorem shear2_not_hermitian : ¬shear2.IsHermitian := by
  intro h
  have h01 := congrFun (congrFun h.eq (0 : Fin 2)) (1 : Fin 2)
  norm_num [shear2, Matrix.conjTranspose_single, Matrix.single] at h01

/-- The two opposite matrices have fair probability. -/
def shearSignLaw : FinDist Bool where
  prob _ := 1/2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fintype.sum_bool]

/-- The fair record selects opposite real signs of the fixed upper-triangular shear. -/
def signedShear (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ := if b then shear2 else -shear2

/-- Both values have zero square, and the fair average is zero. -/
theorem signed_shear_first_sq :
    (∑ b, (shearSignLaw.prob b : ℂ) • signedShear b) = 0 ∧
    (∑ b, (shearSignLaw.prob b : ℂ) • (signedShear b)^2) = 0 := by
  have hsq : shear2^2 = 0 := by
    rw [pow_two, shear2]
    exact Matrix.single_mul_single_of_ne (1 : ℂ) 0 (1 : Fin 2) 0 (by decide) 1
  constructor
  · simp [shearSignLaw, signedShear]
  · simp [shearSignLaw, signedShear, hsq]

/-- The right side of the source's displayed general tail at dimension two, one draw,
unit threshold, unit radius and zero uncentered second moment. -/
def printedShearBound : ℝ := 2 * (2 : ℝ) * Real.exp (-(1 * 1^2 / 2) / (0 + 1 * 1 / 3))

/-- At these parameters, the printed bound is strictly less than the actual mass one. -/
theorem printed_shear_bound_lt_one : printedShearBound < 1 := by
  unfold printedShearBound
  have hE : 4 < Real.exp (3/2) := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.exp_add]
    have hx : (3/2 : ℝ) ≤ Real.exp (1/2) := by linarith [Real.add_one_le_exp (1/2)]
    have hy : (8/3 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hx (Real.exp_pos 1).le]
  rw [show -(1 * (1 : ℝ)^2 / 2) / (0 + 1 * 1 / 3) = -(3/2 : ℝ) by norm_num,
    Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
  linarith

/-- One independent draw of the two opposite shears falsifies the displayed bound for
general matrices. The normalized Pauli snapshots in the paper are Hermitian. -/
theorem nonhermitian_source_tail_fails :
    (∑ b, (shearSignLaw.prob b : ℂ) • signedShear b) = 0 ∧
    (∑ b, (shearSignLaw.prob b : ℂ) • (signedShear b)^2) = 0 ∧
    (∀ b, ‖signedShear b‖ = 1) ∧
    (∑ b ∈ Finset.univ.filter (fun b : Bool => 1 ≤ ‖signedShear b‖), shearSignLaw.prob b) =
      1 ∧ printedShearBound < 1 := by
  have hnorm (b : Bool) : ‖signedShear b‖ = 1 := by
    cases b <;> simp [signedShear, shear2_norm]
  refine ⟨signed_shear_first_sq.1, signed_shear_first_sq.2, hnorm, ?_, printed_shear_bound_lt_one⟩
  simp only [hnorm, le_refl]
  exact shearSignLaw.sum_one

end Qatlib.Papers.ManyBodyLearn21.GroundLearning
