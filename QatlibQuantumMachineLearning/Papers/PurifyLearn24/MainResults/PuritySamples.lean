/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PurityReadout
public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowVariance.ShadowPurityConsumers
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Single-copy purity estimation on the purifying register

In [PurifyLearn24], Theorem 3, a bounded-size purifying register permits
estimating the purity of the other register using a fixed number of
single-copy measurements. The estimator below uses the tensor Pauli
measurement law and its purity kernel on that small register.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowVariance
open scoped BigOperators ComplexOrder Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- A small-register measurement on the purification gives the same
trace weight as measuring its marginal. -/
theorem small_measure_trace {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (X : Matrix (A × B) (A × B) ℂ) (E : Matrix B B ℂ) :
    (X * ((1 : Matrix A A ℂ) ⊗ₖ E)).trace = (traceFirst X * E).trace := by
  have entry (a : A) (b : B) :
      (X * ((1 : Matrix A A ℂ) ⊗ₖ E)) (a, b) (a, b) =
        ∑ b', X (a, b) (a, b') * E b' b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single a]
    · simp
    · intro a' ha
      simp [ha]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, entry,
    Matrix.mul_apply, traceFirst, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The small marginal of a normalized purification is a density operator. -/
theorem purify_small_density {A : Type*} [Fintype A] (k : ℕ)
    (ψ : Matrix A (Fin (2 ^ k)) ℂ) (hψ : (pureState ψ).trace = 1) :
    IsDensityOperator (traceFirst (pureState ψ)) := by
  refine ⟨?_, ?_⟩
  · rw [traceFirst_pure]
    exact (Matrix.posSemidef_conjTranspose_mul_self ψ).transpose
  · rw [← hψ]
    simp only [Matrix.trace, Matrix.diag, traceFirst, Fintype.sum_prod_type]
    rw [Finset.sum_comm]

/-- The Born law used by the estimator is the measured record law on one
copy of the purification, with the identity on the unmeasured register. -/
theorem purity_record_mass {A : Type*} [Fintype A] [DecidableEq A] (k : ℕ)
    (ψ : Matrix A (Fin (2 ^ k)) ℂ) (hψ : (pureState ψ).trace = 1)
    (o : Fin k → Fin 3 × Bool) :
    let K := tensorPauliKraus k o
    ((tensorPauliLaw k (traceFirst (pureState ψ)) (purify_small_density k ψ hψ)).prob o : ℂ) =
      (pureState ψ * ((1 : Matrix A A ℂ) ⊗ₖ (Kᴴ * K))).trace := by
  dsimp only
  rw [small_measure_trace, Matrix.trace_mul_comm]
  exact tensorPauliLaw_complex_mass k (traceFirst (pureState ψ)) (purify_small_density k ψ hψ) o

/-- A sufficient one-copy shot count for the Pauli purity estimator. It
depends on the count of purifying qubits and the requested additive error. -/
noncomputable def purityShots (k : ℕ) (ε : ℝ) : ℕ :=
  max 2 ⌈96 * (25 : ℝ) ^ k / ε ^ 2⌉₊

private theorem purity_shot_budget (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let L := purityShots k ε
    16 * (4 * (5 : ℝ) ^ k / (L : ℝ) +
      2 * (25 : ℝ) ^ k / ((L : ℝ) * (L - 1 : ℕ))) ≤ ε ^ 2 := by
  dsimp only
  let L := purityShots k ε
  change 16 * (4 * (5 : ℝ) ^ k / (L : ℝ) +
    2 * (25 : ℝ) ^ k / ((L : ℝ) * (L - 1 : ℕ))) ≤ ε ^ 2
  have hL : 2 ≤ L := le_max_left _ _
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL₁ : 1 ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L - 1)
  have hceil : 96 * (25 : ℝ) ^ k / ε ^ 2 ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
  have hp : (5 : ℝ) ^ k ≤ 25 ^ k := by
    gcongr
    norm_num
  have hprod : (L : ℝ) ≤ (L : ℝ) * ((L - 1 : ℕ) : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL₁ hL₀.le
  calc
    _ ≤ 16 * (4 * (25 : ℝ) ^ k / (L : ℝ) + 2 * (25 : ℝ) ^ k / (L : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (by norm_num)) hL₀.le)
        (div_le_div_of_nonneg_left (by positivity) hL₀ hprod)
    _ = 96 * (25 : ℝ) ^ k / (L : ℝ) := by ring
    _ ≤ ε ^ 2 := by
      apply (div_le_iff₀ hL₀).mpr
      simpa only [mul_comm (L : ℝ) (ε ^ 2)] using
        (div_le_iff₀ (sq_pos_of_pos hε)).mp hceil

/-- The physical single-copy Pauli records on the small marginal estimate
the large-register purity with failure probability at most one eighth.
The shot count is independent of the dimension of the large register. -/
theorem purify_purity_shots {A : Type*} [Fintype A] [DecidableEq A] (k : ℕ)
    (ψ : Matrix A (Fin (2 ^ k)) ℂ) (hψ : (pureState ψ).trace = 1)
    {ε : ℝ} (hε : 0 < ε) :
    let ρ := traceFirst (pureState ψ)
    let p := tensorPauliLaw k ρ (purify_small_density k ψ hψ)
    let L := purityShots k ε
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin 1 → Fin L → Fin k → Fin 3 × Bool =>
      ε < |tensorPurityMedian k L 1 ω - (Matrix.trace (traceSecond (pureState ψ) ^ 2)).re|),
        ∏ i, p.probOf (ω i)) ≤ 1 / 8 := by
  dsimp only
  rw [trace_moments ψ 1]
  rw [show 1 + 1 = 2 by rfl, pow_two]
  have h := tensor_purity_same_born_records_median_bound k (purityShots k ε) 0
      (traceFirst (pureState ψ)) (purify_small_density k ψ hψ) ε (le_max_left _ _) hε
      (purity_shot_budget k hε)
  exact h.trans (by norm_num)

/-- Each record uses one copy, independently of the dimension of the
unmeasured register. The local program uses two gates and one measurement
per purifying qubit per copy. -/
theorem purity_record_cost (k : ℕ) (ε : ℝ)
    (ω : Fin 1 → Fin (purityShots k ε) → Fin k → Fin 3 × Bool) :
    tensorPauliFreshResourceCounts k (purityShots k ε) 1 ω =
      (purityShots k ε, 2 * k * purityShots k ε, k * purityShots k ε, 0) := by
  rw [tensorPauliFreshResourceCounts_spec, one_mul]

end Qatlib.Papers.PurifyLearn24.MainResults
