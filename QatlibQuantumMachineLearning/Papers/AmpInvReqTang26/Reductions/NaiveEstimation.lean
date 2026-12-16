/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.NaiveAmplificationTrial
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.NaiveEstimationStats
public import Qatlib.Concepts.Optimization.Learning.LinearLearning.ConcisePipeline.RandomizedCost

@[expose] public section

/-!
# Naive forward-query amplitude estimation

The estimator in [TangWright2025], Section 1, prepares fresh copies using
only `X` and measures each flag. The joint record law is the independent
product of the actual Born laws. Its paid query count is the sum of the
measured words' query counts. The resulting estimator has strict additive
amplitude error with probability at least `0.99`.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open scoped ENNReal

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The finite single-shot law of the common physical flag trial. -/
def naiveEstimationShotLaw (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) : FinDist Bool :=
  ofPMF (naiveAmplificationCoin X hX start)

/-- The single-shot real probabilities are the actual good Born mass and its complement. -/
theorem naive_estimation_shot_masses (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) :
    let a := preparationAmplitude start (fun z => !z.2) X
    (naiveEstimationShotLaw X hX start).prob true = a ^ 2 ∧
      (naiveEstimationShotLaw X hX start).prob false = 1 - a ^ 2 := by
  let a := preparationAmplitude start (fun z => !z.2) X
  obtain ⟨ha, haOne⟩ := preparationAmplitude_bounds start (fun z => !z.2) X hX
  have haSq : a ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha haOne 2
  change (naiveAmplificationCoin X hX start true).toReal = a ^ 2 ∧
    (naiveAmplificationCoin X hX start false).toReal = 1 - a ^ 2
  rw [naive_amplification_coin_true, naive_amplification_coin_false]
  exact ⟨ENNReal.toReal_ofReal (sq_nonneg a), ENNReal.toReal_ofReal (sub_nonneg.mpr haSq)⟩

/-- Independent fresh preparations produce a product record of actual
flag measurement outcomes. -/
def naiveEstimationRecords (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (N : ℕ) : FinDist (Fin N → Bool) :=
  independent fun _ => naiveEstimationShotLaw X hX start

/-- The record mass factors into the Bernoulli probability of each actual
measured flag. A true record bit denotes the physical zero flag. -/
theorem naive_estimation_record_probability (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) {N : ℕ} (ω : Fin N → Bool) :
    let a := preparationAmplitude start (fun z => !z.2) X
    (naiveEstimationRecords X hX start N).prob ω =
      ∏ i, if ω i then a ^ 2 else 1 - a ^ 2 := by
  obtain ⟨ht, hf⟩ := naive_estimation_shot_masses X hX start
  dsimp only
  change (∏ i : Fin N, (naiveEstimationShotLaw X hX start).prob (ω i)) = _
  apply Finset.prod_congr rfl
  intro i _
  cases ω i <;> simp [ht, hf]

/-- Read the amplitude estimate and charge the sum of the forward queries
from the actual observed branch records. -/
def naiveEstimationRun (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (N : ℕ) : CostedLaw ℝ :=
  (toPMF (naiveEstimationRecords X hX start N)).map (fun ω =>
    (naiveAmplitudeEstimate ω, ∑ i, (naiveAmplificationOutcome X start (ω i)).queries))

/-- Every record pays exactly one forward query per independently sampled flag. -/
theorem naive_estimation_exact_query_cost (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (N : ℕ) :
    naiveEstimationRun X hX start N =
      (toPMF (naiveEstimationRecords X hX start N)).map (fun ω => (naiveAmplitudeEstimate ω, N)) := by
  unfold naiveEstimationRun
  congr 1
  funext ω
  simp [naiveAmplificationOutcome]

/-- The Born-based estimator attains the strict amplitude guarantee
within the stated deterministic budget, once `N*eps^2 ≥ 100`. -/
theorem naive_estimation_accuracy_within_budget (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (N : ℕ) (hN : 0 < N)
    (eps : ℝ) (he : 0 < eps) (hBudget : 100 ≤ (N : ℝ) * eps ^ 2) :
    let a := preparationAmplitude start (fun z => !z.2) X
    ENNReal.ofReal 0.99 ≤ CostedLaw.within (naiveEstimationRun X hX start N) N
      (fun est => |est - a| < eps) := by
  let a := preparationAmplitude start (fun z => !z.2) X
  let P := naiveEstimationRecords X hX start N
  obtain ⟨ha, haOne⟩ := preparationAmplitude_bounds start (fun z => !z.2) X hX
  obtain ⟨ht, hf⟩ := naive_estimation_shot_masses X hX start
  have hGood : 0.99 ≤ eventMass P (fun ω => |naiveAmplitudeEstimate ω - a| < eps) :=
    naive_amplitude_estimate_success_mass hN (naiveEstimationShotLaw X hX start)
      a eps ha haOne he ht hf hBudget
  change ENNReal.ofReal 0.99 ≤ CostedLaw.within (naiveEstimationRun X hX start N) N
    (fun est => |est - a| < eps)
  unfold CostedLaw.within CostedLaw.event
  rw [naive_estimation_exact_query_cost, CostedLaw.expectation_map]
  simp only [CostedLaw.expectation, tsum_fintype, toPMF, PMF.ofFintype_apply, le_refl, and_true,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg
    (fun ω _ => (naiveEstimationRecords X hX start N).nonneg ω)]
  exact ENNReal.ofReal_le_ofReal hGood

/-- The fixed number of fresh forward preparations used for error `eps`. -/
def naiveEstimationBudget (eps : ℝ) : ℕ := ⌈100 / eps ^ 2⌉₊

/-- The budget meets the variance requirement and is at most
`101/eps^2` on the small-error interval `0 < eps ≤ 1`. -/
theorem naive_estimation_budget_bounds (eps : ℝ) (he : 0 < eps) :
    0 < naiveEstimationBudget eps ∧ 100 ≤ (naiveEstimationBudget eps : ℝ) * eps ^ 2 ∧
      (eps ≤ 1 → (naiveEstimationBudget eps : ℝ) ≤ 101 / eps ^ 2) := by
  have hsq : 0 < eps ^ 2 := sq_pos_of_pos he
  have hlo : 100 / eps ^ 2 ≤ (naiveEstimationBudget eps : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < naiveEstimationBudget eps :=
    (by positivity : (0 : ℝ) < 100 / eps ^ 2).trans_le hlo
  refine ⟨by exact_mod_cast hpos, (div_le_iff₀ hsq).mp hlo, ?_⟩
  intro heOne
  have hceil : (naiveEstimationBudget eps : ℝ) < 100 / eps ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hle : eps ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ he.le heOne 2
  have hone : 1 ≤ 1 / eps ^ 2 := (le_div_iff₀ hsq).2 (by simpa using hle)
  calc
    _ ≤ 100 / eps ^ 2 + 1 := hceil.le
    _ ≤ 100 / eps ^ 2 + 1 / eps ^ 2 := add_le_add_right hone _
    _ = 101 / eps ^ 2 := by rw [← add_div]; norm_num

/-- The naive algorithm uses only forward queries, reaches the original
strict additive-error confidence for every positive error tolerance,
and has a quadratic deterministic query bound for small error. -/
theorem naive_forward_amplitude_estimation (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (eps : ℝ) (he : 0 < eps) :
    let B := naiveEstimationBudget eps
    let a := preparationAmplitude start (fun z => !z.2) X
    (ENNReal.ofReal 0.99 ≤ CostedLaw.within (naiveEstimationRun X hX start B) B
      (fun est => |est - a| < eps)) ∧
      (eps ≤ 1 → (B : ℝ) ≤ 101 / eps ^ 2) := by
  obtain ⟨hN, hBudget, hScale⟩ := naive_estimation_budget_bounds eps he
  exact ⟨naive_estimation_accuracy_within_budget X hX start _ hN eps he hBudget, hScale⟩

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
