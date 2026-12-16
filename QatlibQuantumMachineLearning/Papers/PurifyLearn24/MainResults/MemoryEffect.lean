/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.MemoryRound
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Effective two-copy POVM for a bounded-memory round

The node measurement of [PurifyLearn24], Appendix C.2.b can be written
as a POVM on the two input copies. Pulling back the second effect by the
first Kraus operator tensored with the identity preserves positivity and
gives the same unnormalized joint law.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- The effect on both input copies for a fixed pair of measurement outcomes. -/
def memoryEffect {n k : ℕ} (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (E : Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ :=
  let R := M ⊗ₖ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  Rᴴ * E * R

/-- Pullback of a positive second-stage effect gives a positive two-copy effect. -/
theorem memory_eff_pos {n k : ℕ} (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    {E : Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ}
    (hE : E.PosSemidef) : (memoryEffect M E).PosSemidef :=
  hE.conjTranspose_mul_mul_same _

/-- Measuring the pulled-back effect on both input copies gives the actual
joint probability in the sequential memory protocol. -/
theorem memory_eff_prob {n k : ℕ} (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (E : Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ) :
    ((ρ ⊗ₖ ρ) * memoryEffect M E).trace = (((memoryBranch M ρ) ⊗ₖ ρ) * E).trace := by
  let R := M ⊗ₖ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  have hR : R * (ρ ⊗ₖ ρ) * Rᴴ = (memoryBranch M ρ) ⊗ₖ ρ := by
    dsimp [R]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, memoryBranch]
  change ((ρ ⊗ₖ ρ) * (Rᴴ * E * R)).trace = _
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hR]

/-- When both observation stages are complete, the effective two-copy
effects sum to the identity. The second POVM may depend on the first outcome. -/
theorem memory_eff_sum {n k : ℕ} {S X : Type*} [Fintype S] [Fintype X]
    (M : S → Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (E : S → X → Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hM : (∑ s, (M s)ᴴ * M s) = 1) (hE : ∀ s, (∑ x, E s x) = 1) :
    (∑ s, ∑ x, memoryEffect (M s) (E s x)) = 1 := by
  let I := (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  have hs (s : S) : (∑ x, memoryEffect (M s) (E s x)) = ((M s)ᴴ * M s) ⊗ₖ I := by
    let R := M s ⊗ₖ I
    change (∑ x, Rᴴ * E s x * R) = _
    rw [← Matrix.sum_mul Finset.univ (fun x => Rᴴ * E s x) R,
      ← Matrix.mul_sum Finset.univ (E s) Rᴴ, hE, Matrix.mul_one]
    dsimp [R, I]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [hs]
  have hsum : (∑ s, ((M s)ᴴ * M s) ⊗ₖ I) = (∑ s, (M s)ᴴ * M s) ⊗ₖ I := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]
  rw [hsum, hM, Matrix.one_kronecker_one]

end Qatlib.Papers.PurifyLearn24.MainResults
