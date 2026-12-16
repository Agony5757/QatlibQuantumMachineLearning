/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Two-copy rounds with bounded quantum memory

[PurifyLearn24], Appendix C, Definition 2 keeps only `k` qubits after the
first measurement on an `n`-qubit input. The second POVM acts on that
branch of memory and the fresh second copy. Its joint trace can be
computed before normalizing the memory branch.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- The unnormalized `k`-qubit memory after the first outcome. -/
def memoryBranch {n k : ℕ} (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  M * ρ * Mᴴ

/-- The first-round branch weight equals its effect probability. -/
theorem memory_trace {n k : ℕ} (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (memoryBranch M ρ).trace = (ρ * (Mᴴ * M)).trace := by
  rw [memoryBranch, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- Multiplying the conditional second-copy measurement by the probability
of the first outcome gives the joint trace with the unnormalized memory. -/
theorem memory_joint {n k : ℕ} (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (E : Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hnz : (memoryBranch M ρ).trace ≠ 0) :
    (memoryBranch M ρ).trace *
      (((((memoryBranch M ρ).trace)⁻¹ • memoryBranch M ρ) ⊗ₖ ρ) * E).trace =
      (((memoryBranch M ρ) ⊗ₖ ρ) * E).trace := by
  rw [Matrix.smul_kronecker, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]

/-- Forgetting the second outcome of a complete POVM leaves the first
memory outcome's trace. This holds without a nonzero-branch assumption. -/
theorem memory_marginal {n k : ℕ} {X : Type*} [Fintype X]
    (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : ρ.trace = 1)
    (E : X → Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hE : (∑ i, E i) = 1) :
    (∑ i, (((memoryBranch M ρ) ⊗ₖ ρ) * E i).trace) = (memoryBranch M ρ).trace := by
  rw [← Matrix.trace_sum, ← Finset.mul_sum, hE, Matrix.mul_one,
    Matrix.trace_kronecker, hρ, mul_one]

end Qatlib.Papers.PurifyLearn24.MainResults
