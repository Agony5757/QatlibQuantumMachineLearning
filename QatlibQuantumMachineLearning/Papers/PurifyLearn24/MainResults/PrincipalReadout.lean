/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PurityReadout
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Condition on a single Schmidt component

[PurifyLearn24], Observation 3 selects a principal component using the
projector onto the matching eigenstate of the small marginal. The
unnormalized large-register operator carries the corresponding eigenvalue.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

/-- Inserting a cross operator between two small-register vectors returns
the cross operator between the corresponding large-register contractions. -/
theorem cross_trace (ψ : Matrix A B ℂ) (v w : B → ℂ) :
    traceSecond (pureState ψ *
      ((1 : Matrix A A ℂ) ⊗ₖ Matrix.vecMulVec v (fun b => star (w b)))) =
      Matrix.vecMulVec (ψ *ᵥ fun b => star (w b))
        (fun a => star ((ψ *ᵥ fun b => star (v b)) a)) := by
  have hconj : v ᵥ* ψᴴ = (fun a => star ((ψ *ᵥ fun b => star (v b)) a)) := by
    funext a
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      star_sum, star_mul, star_star]
  rw [weighted_trace, Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hconj]

/-- Inserting the rank-one operator for a small-register vector `v` leaves
the outer product of the contracted large-register amplitudes. -/
theorem rankone_trace (ψ : Matrix A B ℂ) (v : B → ℂ) :
    traceSecond (pureState ψ *
      ((1 : Matrix A A ℂ) ⊗ₖ Matrix.vecMulVec v (fun b => star (v b)))) =
      Matrix.vecMulVec (ψ *ᵥ fun b => star (v b))
        (fun a => star ((ψ *ᵥ fun b => star (v b)) a)) :=
  cross_trace ψ v v

/-- Conditioning on the small-register member of a Schmidt pair of weight
`z` returns the corresponding large-register rank-one operator weighted by
`z`, as stated in [PurifyLearn24], Observation 3. -/
theorem schmidt_branch (ψ : Matrix A B ℂ) (u : A → ℂ) (v : B → ℂ)
    {z : ℝ} (hz : 0 ≤ z) (hpair : (ψ *ᵥ fun b => star (v b)) = (Real.sqrt z : ℂ) • u) :
    traceSecond (pureState ψ *
      ((1 : Matrix A A ℂ) ⊗ₖ Matrix.vecMulVec v (fun b => star (v b)))) =
      (z : ℂ) • Matrix.vecMulVec u (fun a => star (u a)) := by
  rw [rankone_trace, hpair]
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  have hroot : (Real.sqrt z : ℂ) * (Real.sqrt z : ℂ) = (z : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hz]
  calc
    _ = ((Real.sqrt z : ℂ) * (Real.sqrt z : ℂ)) * (u i * (starRingEnd ℂ) (u j)) := by ring
    _ = _ := by rw [hroot]

end Qatlib.Papers.PurifyLearn24.MainResults
