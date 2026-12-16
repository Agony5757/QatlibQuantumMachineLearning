/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.MemorySwap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The full bounded-memory swap second moment

For the two-stage instrument in [PurifyLearn24], Appendix C.2.b,
the first-stage support has dimension at most that of the quantum memory.
Completeness of the second-stage POVM then bounds the sum of squared swap
traces divided by the reference trace of their respective outcomes.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Foundations.MatrixGeometry.StochasticFrame (swap swap_adjoint)
open scoped BigOperators ComplexOrder Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

private theorem row_projection {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix J I ℂ) :
    ∃ P : Matrix I I ℂ, P.IsHermitian ∧ P * P = P ∧ M * P = M ∧
      P.trace.re ≤ (Fintype.card J : ℝ) := by
  let C := Mᴴ * M
  let P := pinv C * C
  have hC : C.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self _
  have hc : pinv C * C = C * pinv C := (mul_pinv_comm hC).symm
  refine ⟨P, ?_, ?_, gram_mul_pinv_mul M, ?_⟩
  · change (pinv C * C).IsHermitian
    rw [hc]
    exact isHermitian_mul_pinv hC
  · change (pinv C * C) * (pinv C * C) = pinv C * C
    rw [← Matrix.mul_assoc, pinv_mul_pinv hC]
  · have hpsd : (1 - M * pinv C * Mᴴ).PosSemidef := by
      simpa only [C, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
        posSemidef_gram_schur (1 : Matrix J J ℂ) M
    have htr : (M * pinv C * Mᴴ).trace = P.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      exact Matrix.trace_mul_comm _ _
    have hn := (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
    rw [Matrix.trace_sub, Matrix.trace_one, htr, Complex.sub_re, Complex.natCast_re] at hn
    exact sub_nonneg.mp hn

private theorem swap_tensor {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ) :
    swap * (P ⊗ₖ (1 : Matrix I I ℂ)) * swap = (1 : Matrix I I ℂ) ⊗ₖ P := by
  have hrow (X : Matrix (I × I) (I × I) ℂ) (a b : I × I) :
      (swap (I := I) * X : Matrix (I × I) (I × I) ℂ) a b = X a.swap b := by
    change ((Equiv.prodComm I I).toPEquiv.toMatrix * X : Matrix (I × I) (I × I) ℂ) a b = _
    rw [PEquiv.toMatrix_mul_apply]
    rfl
  have hcol (X : Matrix (I × I) (I × I) ℂ) (a b : I × I) :
      (X * swap (I := I) : Matrix (I × I) (I × I) ℂ) a b = X a b.swap := by
    have h := hrow Xᴴ b a
    rw [← swap_adjoint, ← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply] at h
    exact star_injective h
  ext a b
  rw [hcol, hrow, Matrix.kronecker_apply, Matrix.kronecker_apply, mul_comm]
  rfl

/-- The sum of squared swap traces divided by the positive reference traces
is bounded by the product of the memory dimension and the copy dimension.
Zero-mass outcomes contribute zero. The second POVM may depend on the
first outcome. -/
theorem memory_swap_moment {n k : ℕ} {S X : Type*} [Fintype S] [Fintype X]
    (M : S → Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (E : S → X → Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hM : (∑ s, (M s)ᴴ * M s) = 1) (hEc : ∀ s, (∑ x, E s x) = 1)
    (hE : ∀ s x, (E s x).PosSemidef) :
    (∑ s, ∑ x, ‖(memoryEffect (M s) (E s x) * swap).trace‖ ^ 2 /
      (memoryEffect (M s) (E s x)).trace.re) ≤ (2 : ℝ) ^ k * 2 ^ n := by
  classical
  have hs (s : S) :
      (∑ x, ‖(memoryEffect (M s) (E s x) * swap).trace‖ ^ 2 /
        (memoryEffect (M s) (E s x)).trace.re) ≤
        (2 : ℝ) ^ k * ((M s)ᴴ * M s).trace.re := by
    obtain ⟨P, hP, hPP, hMP, hPtr⟩ := row_projection (M s)
    let R := M s ⊗ₖ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    let P₂ := P ⊗ₖ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    let W := swap (I := Fin (2 ^ n))
    let A := (M s * (M s)ᴴ) ⊗ₖ P
    have hA : R * W * P₂ * W * Rᴴ = A := by
      have hswap : W * P₂ * W = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ P :=
        swap_tensor P
      rw [Matrix.mul_assoc R W P₂, Matrix.mul_assoc R _ W, hswap]
      dsimp only [R, A]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    have hPpos : P.PosSemidef := by
      have h := Matrix.posSemidef_conjTranspose_mul_self P
      rwa [hP.eq, hPP] at h
    have hApos : A.PosSemidef :=
      (Matrix.posSemidef_self_mul_conjTranspose (M s)).kronecker hPpos
    have hterm (x : X) :
        ‖(memoryEffect (M s) (E s x) * W).trace‖ ^ 2 /
          (memoryEffect (M s) (E s x)).trace.re ≤ (E s x * A).trace.re := by
      by_cases hm : 0 < (memoryEffect (M s) (E s x)).trace.re
      · have h := memory_swap_term (M s) (E s x) (hE s x) P hP hPP hMP hm
        change _ ≤ (E s x * (R * W * P₂ * W * Rᴴ)).trace.re at h
        rwa [hA] at h
      · have hn := (Complex.nonneg_iff.mp (memory_eff_pos (M s) (hE s x)).trace_nonneg).1
        have hz := le_antisymm (le_of_not_gt hm) hn
        rw [hz, div_zero]
        let Z := psqrt (E s x)
        have hZ : Zᴴ * Z = E s x := conjTranspose_psqrt_mul_psqrt (hE s x)
        have hp : 0 ≤ (Z * A * Zᴴ).trace := (hApos.mul_mul_conjTranspose_same Z).trace_nonneg
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hZ] at hp
        exact (Complex.nonneg_iff.mp hp).1
    calc
      _ ≤ ∑ x, (E s x * A).trace.re := Finset.sum_le_sum fun x _ => hterm x
      _ = A.trace.re := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hEc s, Matrix.one_mul]
      _ ≤ _ := by
        have hn := (Complex.nonneg_iff.mp
          (Matrix.posSemidef_conjTranspose_mul_self (M s)).trace_nonneg).1
        have hi := (Complex.nonneg_iff.mp
          (Matrix.posSemidef_conjTranspose_mul_self (M s)).trace_nonneg).2.symm
        dsimp only [A]
        rw [Matrix.trace_kronecker, Matrix.trace_mul_comm (M s), Complex.mul_re, hi, zero_mul,
          sub_zero, mul_comm]
        apply mul_le_mul_of_nonneg_right _ hn
        simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using hPtr
  calc
    _ ≤ ∑ s, (2 : ℝ) ^ k * ((M s)ᴴ * M s).trace.re := Finset.sum_le_sum fun s _ => hs s
    _ = _ := by
      rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, hM, Matrix.trace_one,
        Complex.natCast_re, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- Under the maximally mixed two-copy reference law, the swap score
has second moment bounded by the memory dimension divided by the input
dimension, uniformly over the full adaptive two-stage instrument. -/
theorem memory_swap_ref {n k : ℕ} {S X : Type*} [Fintype S] [Fintype X]
    (M : S → Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (E : S → X → Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hM : (∑ s, (M s)ᴴ * M s) = 1) (hEc : ∀ s, (∑ x, E s x) = 1)
    (hE : ∀ s x, (E s x).PosSemidef) :
    ((∑ s, ∑ x, ‖(memoryEffect (M s) (E s x) * swap).trace‖ ^ 2 /
      (memoryEffect (M s) (E s x)).trace.re) / ((2 : ℝ) ^ n) ^ 2) ≤
      (2 : ℝ) ^ k / 2 ^ n := by
  calc
    _ ≤ ((2 : ℝ) ^ k * 2 ^ n) / ((2 : ℝ) ^ n) ^ 2 := div_le_div_of_nonneg_right
      (memory_swap_moment M E hM hEc hE) (sq_nonneg _)
    _ = _ := by field_simp

end Qatlib.Papers.PurifyLearn24.MainResults
