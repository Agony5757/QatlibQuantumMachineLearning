/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.MemoryEffect
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.ForMathlib.PseudoInverse
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.StochasticFrame.SwapCompression
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second moment of a bounded-memory swap statistic

[PurifyLearn24], Appendix C.2.b uses a swap statistic for each pair of
outcomes in the two-copy memory instrument. The support projection on
the first input restricts its weighted squared moment through a
Hilbert–Schmidt Cauchy–Schwarz bound.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Foundations.MatrixGeometry.StochasticFrame (swap swap_adjoint)
open scoped Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem trace_cauchy (X Y : Matrix J I ℂ) :
    ‖(X * Yᴴ).trace‖ ^ 2 ≤ (X * Xᴴ).trace.re * (Y * Yᴴ).trace.re := by
  let vec (A : Matrix J I ℂ) : EuclideanSpace ℂ (J × I) := WithLp.toLp 2 (fun z => A z.1 z.2)
  have h (A B : Matrix J I ℂ) : inner ℂ (vec B) (vec A) = (A * Bᴴ).trace := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, vec]
    rfl
  rw [← h X Y, ← h X X, ← h Y Y]
  change _ ≤ RCLike.re (inner ℂ (vec X) (vec X)) * RCLike.re (inner ℂ (vec Y) (vec Y))
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm (vec Y) (vec X)).trans_eq (mul_comm _ _)) 2

variable [DecidableEq J]

/-- For one second-stage outcome, the squared swap trace is at most the
unweighted mass times the contribution from the swapped input support.
The support condition means that the first-stage map factors through
the indicated orthogonal projection. -/
theorem swap_trace_sq (R : Matrix J I ℂ) (S : Matrix I I ℂ) (hS : S.IsHermitian)
    (P : Matrix I I ℂ) (hP : P.IsHermitian) (hid : P * P = P) (hRP : R * P = R)
    (E : Matrix J J ℂ) (hE : E.PosSemidef) :
    ‖(E * (R * S * Rᴴ)).trace‖ ^ 2 ≤
      (E * (R * Rᴴ)).trace.re * (E * (R * S * P * S * Rᴴ)).trace.re := by
  let W := psqrt E
  have hW : Wᴴ * W = E := conjTranspose_psqrt_mul_psqrt hE
  let X := W * R
  let Y := W * (R * S * P)
  have hback (A : Matrix J J ℂ) : (W * A * Wᴴ).trace = (E * A).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW]
  have hxy : (X * Yᴴ).trace = (E * (R * S * Rᴴ)).trace := by
    rw [← hback]
    congr 1
    simp only [X, Y, Matrix.conjTranspose_mul, hS.eq, hP.eq, ← Matrix.mul_assoc]
    have hr : W * R * P = W * R := by rw [Matrix.mul_assoc, hRP]
    rw [hr]
  have hxx : (X * Xᴴ).trace = (E * (R * Rᴴ)).trace := by
    rw [← hback]
    congr 1
    simp only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hyy : (Y * Yᴴ).trace = (E * (R * S * P * S * Rᴴ)).trace := by
    rw [← hback]
    congr 1
    simp only [Y, Matrix.conjTranspose_mul, hS.eq, hP.eq, ← Matrix.mul_assoc]
    have hp : W * R * S * P * P = W * R * S * P := by rw [Matrix.mul_assoc, hid]
    rw [hp]
  simpa only [hxy, hxx, hyy] using trace_cauchy X Y

/-- The squared swap score of an actual positive-mass two-copy outcome,
weighted by its maximally mixed mass before normalization, is controlled
by the swapped support of the first-stage map. -/
theorem memory_swap_term {n k : ℕ}
    (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (E : Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hE : E.PosSemidef) (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hP : P.IsHermitian) (hid : P * P = P) (hMP : M * P = M)
    (hmass : 0 < (memoryEffect M E).trace.re) :
    let R : Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
      M ⊗ₖ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    let P₂ : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
      P ⊗ₖ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    let S := swap (I := Fin (2 ^ n))
    ‖(memoryEffect M E * S).trace‖ ^ 2 / (memoryEffect M E).trace.re ≤
      (E * (R * S * P₂ * S * Rᴴ)).trace.re := by
  let R : Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
    M ⊗ₖ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  let P₂ : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
    P ⊗ₖ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  let S := swap (I := Fin (2 ^ n))
  change ‖(memoryEffect M E * S).trace‖ ^ 2 / (memoryEffect M E).trace.re ≤
    (E * (R * S * P₂ * S * Rᴴ)).trace.re
  have hP₂ : P₂.IsHermitian := by
    change P₂ᴴ = P₂
    dsimp only [P₂]
    rw [Matrix.conjTranspose_kronecker, hP.eq, Matrix.conjTranspose_one]
  have hid₂ : P₂ * P₂ = P₂ := by
    dsimp only [P₂]
    rw [← Matrix.mul_kronecker_mul, hid, Matrix.one_mul]
  have hRP₂ : R * P₂ = R := by
    dsimp only [R, P₂]
    rw [← Matrix.mul_kronecker_mul, hMP, Matrix.one_mul]
  have hm : (memoryEffect M E).trace = (E * (R * Rᴴ)).trace := by
    change (Rᴴ * E * R).trace = _
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hs : (memoryEffect M E * S).trace = (E * (R * S * Rᴴ)).trace := by
    change (Rᴴ * E * R * S).trace = _
    calc
      _ = (Rᴴ * (E * (R * S))).trace := by simp only [Matrix.mul_assoc]
      _ = ((E * (R * S)) * Rᴴ).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have hS : S.IsHermitian := swap_adjoint
  have h := swap_trace_sq R S hS P₂ hP₂ hid₂ hRP₂ E hE
  apply (div_le_iff₀ hmass).mpr
  rw [hs, hm, mul_comm]
  exact h

end Qatlib.Papers.PurifyLearn24.MainResults
