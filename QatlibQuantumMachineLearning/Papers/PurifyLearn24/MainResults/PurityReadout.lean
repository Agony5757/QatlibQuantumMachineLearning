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
# Trace powers and virtual cooling from a purification

For the finite bipartite amplitude matrix of a pure state, the two reductions
are the two Gram matrices, with a transpose on the second one in the coefficient
convention used here. [PurifyLearn24], Observations 1–2 use these reductions for
purity readout and for powering the larger density matrix via an operation on the
small register.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The bipartite pure-state operator formed from its amplitudes. -/
def pureState (ψ : Matrix A B ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun x y => ψ x.1 x.2 * star (ψ y.1 y.2)

/-- Trace out the second register by summing its diagonal indices. -/
def traceSecond (X : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a a' => ∑ b, X (a, b) (a', b)

/-- Trace out the first register by summing its diagonal indices. -/
def traceFirst (X : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ a, X (a, b) (a, b')

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
/-- The first marginal of a bipartite pure-state operator is the row Gram matrix. -/
theorem traceSecond_pure (ψ : Matrix A B ℂ) :
    traceSecond (pureState ψ) = ψ * ψᴴ := by
  ext a a'
  rfl

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- The second marginal is the transpose of the column Gram matrix. -/
theorem traceFirst_pure (ψ : Matrix A B ℂ) :
    traceFirst (pureState ψ) = (ψᴴ * ψ)ᵀ := by
  ext b b'
  change (∑ a, ψ a b * star (ψ a b')) = ∑ a, star (ψ a b') * ψ a b
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- A positive power of the first Gram matrix can be evaluated using the other Gram matrix. -/
theorem row_gram_pow (ψ : Matrix A B ℂ) (t : ℕ) :
    (ψ * ψᴴ) ^ (t + 1) = ψ * (ψᴴ * ψ) ^ t * ψᴴ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ (ψ * ψᴴ) (t + 1), ih, pow_succ (ψᴴ * ψ) t]
    simp only [Matrix.mul_assoc]

/-- All positive trace powers of the two reductions coincide. At exponent two this gives
the subsystem purity identity in [PurifyLearn24], Observation 1. -/
theorem trace_moments (ψ : Matrix A B ℂ) (t : ℕ) :
    Matrix.trace (traceSecond (pureState ψ) ^ (t + 1)) =
      Matrix.trace (traceFirst (pureState ψ) ^ (t + 1)) := by
  rw [traceSecond_pure, traceFirst_pure, row_gram_pow, ← Matrix.transpose_pow,
    Matrix.trace_transpose, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

omit [DecidableEq B] in
/-- Multiplication by an operator on the second register followed by discarding that
register is right insertion of the transposed test operator between amplitude matrices. -/
theorem weighted_trace (ψ : Matrix A B ℂ) (T : Matrix B B ℂ) :
    traceSecond (pureState ψ * ((1 : Matrix A A ℂ) ⊗ₖ T)) = ψ * Tᵀ * ψᴴ := by
  classical
  ext a a'
  have entry (b : B) :
      (pureState ψ * ((1 : Matrix A A ℂ) ⊗ₖ T)) (a, b) (a', b) =
        ∑ b' : B, ψ a b * star (ψ a' b') * T b' b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single a']
    · simp [pureState]
    · intro a₀ ha₀
      simp [pureState, ha₀]
  simp only [traceSecond, entry, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun b' _ => by ac_rfl

/-- The virtual cooling identity of [PurifyLearn24], Observation 2. Inserting
the `t`-th power of the second marginal gives the `(t+1)`-st power of the first. -/
theorem virtual_cooling (ψ : Matrix A B ℂ) (t : ℕ) :
    traceSecond (pureState ψ *
      ((1 : Matrix A A ℂ) ⊗ₖ ((traceFirst (pureState ψ)) ^ t))) =
      (traceSecond (pureState ψ)) ^ (t + 1) := by
  rw [weighted_trace, traceSecond_pure, traceFirst_pure, Matrix.transpose_pow,
    Matrix.transpose_transpose, row_gram_pow]

omit [DecidableEq A] [DecidableEq B] in
/-- A nonzero eigenvalue of the second marginal transfers to the first
by multiplying the conjugate-convention eigenvector by the amplitude matrix.
The transferred vector is nonzero. This is the eigenspace map used in
[PurifyLearn24], Observation 3. -/
theorem transfer_eigen {z : ℂ} (hz : z ≠ 0) (ψ : Matrix A B ℂ) (v : B → ℂ)
    (hv : v ≠ 0) (h : (traceFirst (pureState ψ))ᵀ *ᵥ v = z • v) :
    ψ *ᵥ v ≠ 0 ∧ traceSecond (pureState ψ) *ᵥ (ψ *ᵥ v) = z • (ψ *ᵥ v) := by
  have hgram : (ψᴴ * ψ) *ᵥ v = z • v := by
    simpa only [traceFirst_pure, Matrix.transpose_transpose] using h
  constructor
  · intro zero
    have hzero : z • v = 0 := by
      rw [← hgram, ← Matrix.mulVec_mulVec, zero, Matrix.mulVec_zero]
    exact hv ((smul_eq_zero.mp hzero).resolve_left hz)
  · rw [traceSecond_pure, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, hgram, Matrix.mulVec_smul]

end Qatlib.Papers.PurifyLearn24.MainResults
