/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.NaiveAmplificationCost
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality

@[expose] public section

/-!
# Deterministic-budget output of the naive amplification loop

For the state and flag convention in [TangWright2025], Problem 1.1,
stop the repeated forward preparation after a fixed budget and return the
initial basis state if no flag succeeds. The resulting unconditioned
output is the mixture of the actual successful state and this fallback.
Its trace distance from the ideal good state is at most the timeout
probability.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.FairRandomBits.GeometricRetry
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.StoppingCore.BranchCostCore
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open scoped ENNReal

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The probability of a successful halt in the complete capped receipt law. -/
def naiveCappedSuccessMass (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (B : ℕ) : ℝ≥0∞ :=
  CostedLaw.event (branchCostRun (naiveAmplificationRetry X hX start) B (.inr ()))
    (fun receipt => receipt.1 = .inl true)

/-- The success event of the capped run is precisely the sum of the
positive-cost success receipts already evaluated by its finite law. -/
theorem naive_capped_success_mass (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (B : ℕ) :
    naiveCappedSuccessMass X hX start B =
      ENNReal.ofReal (1 - (1 - preparationAmplitude start (fun z => !z.2) X ^ 2) ^ B) := by
  let run := branchCostRun (naiveAmplificationRetry X hX start) B (.inr ())
  have h0 : run (.inl true, 0) = 0 :=
    branchRetry_below_good (naiveAmplificationCoin X hX start) 1 1 B 0 (by omega)
  have hs : naiveCappedSuccessMass X hX start B = ∑' k : ℕ, run (.inl true, k) := by
    classical
    change CostedLaw.event run (fun receipt => receipt.1 = .inl true) = _
    rw [CostedLaw.event, CostedLaw.expectation, ENNReal.tsum_prod']
    calc
      _ = ∑' cfg : Bool ⊕ Unit,
          (if cfg = .inl true then (∑' k : ℕ, run (.inl true, k)) else 0) := by
        apply tsum_congr
        intro cfg
        by_cases h : cfg = .inl true
        · subst cfg
          simp
        · simp [h]
      _ = _ := by
        rw [tsum_eq_single (.inl true) (fun cfg hcfg => by simp [hcfg])]
        simp
  calc
    _ = ∑' k : ℕ, run (.inl true, k) := hs
    _ = ∑ k ∈ Finset.range (B + 1), run (.inl true, k) :=
      tsum_eq_sum (s := Finset.range (B + 1)) fun k hk =>
        naive_amplification_budget_support X hX start B (.inl true) k (by
          have := Finset.mem_range.not.mp hk
          omega)
    _ = ∑ k ∈ Finset.range B, run (.inl true, k + 1) := by
      rw [Finset.sum_range_succ', h0, add_zero]
    _ = _ := naive_amplification_success_by_budget X hX start B

/-- The output on a successful receipt is the normalized observed trial
state. The algorithm uses the initial basis state on a timeout. -/
def naiveCappedReturnedState (X : Matrix (I × Bool) (I × Bool) ℂ)
    (start : I × Bool) (success : Bool) : QState (I × Bool) :=
  let fallback := Qatlib.Foundations.PureStateMath.Ket start
  if success then (ConditionalState (naiveAmplificationOutcome X start true).state).getD fallback
  else fallback

/-- The unconditioned output density of the capped retry, with a normalized
fallback on the complementary event. -/
def naiveCappedAmplificationOutput (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (B : ℕ) : Matrix (I × Bool) (I × Bool) ℂ :=
  let p := (naiveCappedSuccessMass X hX start B).toReal
  let hit := naiveCappedReturnedState X start true
  let miss := naiveCappedReturnedState X start false
  (p : ℂ) • Matrix.vecMulVec hit (star hit) + ((1 - p : ℝ) : ℂ) • Matrix.vecMulVec miss (star miss)

/-- The physical successful trial returns the full good-state vector
used by the source trace-distance contract. -/
theorem naive_capped_success_vector (X : Matrix (I × Bool) (I × Bool) ℂ)
    (start : I × Bool) (ha : 0 < preparationAmplitude start (fun z => !z.2) X) :
    naiveCappedReturnedState X start true = preparationGoodVector start (fun z => !z.2) X := by
  unfold naiveCappedReturnedState
  rw [naive_amplification_trial_success_state X start ha]
  funext ⟨i, flag⟩
  cases flag <;> simp [TensorState, preparationGoodVector, Qatlib.Foundations.PureStateMath.Ket]

/-- Replacing failure by a fixed state makes the total trace error at most
the failure probability, with the same ideal projector as Problem 1.1. -/
theorem naive_capped_amplification_trace_distance (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (B : ℕ)
    (ha : 0 < preparationAmplitude start (fun z => !z.2) X) :
    let a := preparationAmplitude start (fun z => !z.2) X
    let v := preparationGoodVector start (fun z => !z.2) X
    (naiveCappedAmplificationOutput X hX start B - Matrix.vecMulVec v (star v)).traceNorm / 2 ≤
      (1 - a ^ 2) ^ B := by
  let a := preparationAmplitude start (fun z => !z.2) X
  let q := (1 - a ^ 2) ^ B
  let v := preparationGoodVector start (fun z => !z.2) X
  let e := Qatlib.Foundations.PureStateMath.Ket start
  let σ := Matrix.vecMulVec v (star v)
  let τ := Matrix.vecMulVec e (star e)
  obtain ⟨_, haOne⟩ := preparationAmplitude_bounds start (fun z => !z.2) X hX
  have hbase : 0 ≤ 1 - a ^ 2 := by
    apply sub_nonneg.mpr
    simpa only [one_pow] using pow_le_pow_left₀ ha.le haOne 2
  have hq : 0 ≤ q := pow_nonneg hbase B
  have hqOne : q ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hbase (by linarith [sq_nonneg a] : 1 - a ^ 2 ≤ 1) B
  have hMix : naiveCappedAmplificationOutput X hX start B - σ = (q : ℂ) • (τ - σ) := by
    unfold naiveCappedAmplificationOutput
    rw [naive_capped_success_mass, ENNReal.toReal_ofReal (sub_nonneg.mpr hqOne),
      naive_capped_success_vector X start ha]
    change ((1 - q : ℝ) : ℂ) • σ + ((1 - (1 - q) : ℝ) : ℂ) • τ - σ = _
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hv : Normalized v := preparationGoodVector_normalized start (fun z => !z.2) X ha
  have he : Normalized e := normalized_ket start
  have trn (w : QState (I × Bool)) (hw : Normalized w) :
      (Matrix.vecMulVec w (star w)).traceNorm = 1 := by
    rw [traceNorm_rankOne_eq]
    change (∑ x, ‖w x‖ ^ 2) = 1 at hw
    simp only [Complex.normSq_eq_norm_sq, hw, mul_one, Real.sqrt_one]
  have hdist : (τ - σ).traceNorm ≤ 2 := by
    calc
      _ = (τ + -σ).traceNorm := by rw [sub_eq_add_neg]
      _ ≤ τ.traceNorm + (-σ).traceNorm := Matrix.traceNorm_add_le _ _
      _ = 2 := by rw [Matrix.traceNorm_neg, trn e he, trn v hv]; norm_num
  change (naiveCappedAmplificationOutput X hX start B - σ).traceNorm / 2 ≤ q
  rw [hMix, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hq]
  have h := mul_le_mul_of_nonneg_left hdist hq
  linarith

/-- A cap of this many actual forward calls suffices for the full trace
guarantee at a known positive lower bound on the unknown amplitude. -/
def naiveAmplificationBudget (aStar : ℝ) : ℕ := ⌈100 / aStar ^ 2⌉₊

/-- The cap is quadratic in the reciprocal lower amplitude. -/
theorem naive_amplification_budget_bound (aStar : ℝ) (ha : 0 < aStar) (haOne : aStar ≤ 1) :
    (naiveAmplificationBudget aStar : ℝ) ≤ 101 / aStar ^ 2 := by
  have hsq : 0 < aStar ^ 2 := sq_pos_of_pos ha
  have hceil : (naiveAmplificationBudget aStar : ℝ) < 100 / aStar ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hle : aStar ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha.le haOne 2
  have hone : 1 ≤ 1 / aStar ^ 2 := (le_div_iff₀ hsq).2 (by simpa using hle)
  calc
    _ ≤ 100 / aStar ^ 2 + 1 := hceil.le
    _ ≤ 100 / aStar ^ 2 + 1 / aStar ^ 2 := add_le_add_right hone _
    _ = 101 / aStar ^ 2 := by rw [← add_div]; norm_num

/-- At least `100/p` trials give timeout probability at most `0.01`.
A rational bound avoids needing an exponential estimate. -/
theorem naive_amplification_timeout_le (p : ℝ) (hp : 0 ≤ p) (hpOne : p ≤ 1)
    (B : ℕ) (hB : 100 ≤ (B : ℝ) * p) : (1 - p) ^ B ≤ 0.01 := by
  have hq : 0 ≤ (1 - p) ^ B := pow_nonneg (by linarith) _
  have hBern : 1 + (B : ℝ) * p ≤ (1 + p) ^ B := one_add_mul_le_pow (by linarith) B
  have hprod : (1 - p) ^ B * (1 + p) ^ B ≤ 1 := by
    rw [← mul_pow, show (1 - p) * (1 + p) = 1 - p ^ 2 by ring]
    have hpSq : p ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hp hpOne 2
    simpa only [one_pow] using
      pow_le_pow_left₀ (sub_nonneg.mpr hpSq) (by linarith [sq_nonneg p] : 1 - p ^ 2 ≤ 1) B
  have h := (mul_le_mul_of_nonneg_left hBern hq).trans hprod
  have hconst : (101 : ℝ) ≤ 1 + (B : ℝ) * p := by linarith
  have h101 := (mul_le_mul_of_nonneg_left hconst hq).trans h
  linarith

/-- The capped physical retry uses at most the fixed budget and always
returns an output satisfying the original `0.01` trace-distance target
on the promise `a ≥ aStar > 0`. -/
theorem naive_amplification_fixed_budget_accuracy (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (aStar : ℝ) (haStar : 0 < aStar)
    (hPromise : aStar ≤ preparationAmplitude start (fun z => !z.2) X) :
    let B := naiveAmplificationBudget aStar
    let v := preparationGoodVector start (fun z => !z.2) X
    (∀ (cfg : Bool ⊕ Unit) (k : ℕ), B < k →
      branchCostRun (naiveAmplificationRetry X hX start) B (.inr ()) (cfg, k) = 0) ∧
    (naiveCappedAmplificationOutput X hX start B - Matrix.vecMulVec v (star v)).traceNorm / 2 ≤ 0.01 ∧
    (B : ℝ) ≤ 101 / aStar ^ 2 := by
  let B := naiveAmplificationBudget aStar
  let a := preparationAmplitude start (fun z => !z.2) X
  have ha : 0 < a := haStar.trans_le hPromise
  have haOne := (preparationAmplitude_bounds start (fun z => !z.2) X hX).2
  have hpOne : a ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha.le haOne 2
  have hB : 100 ≤ (B : ℝ) * a ^ 2 := by
    have hceil : 100 / aStar ^ 2 ≤ (B : ℝ) := Nat.le_ceil _
    exact ((div_le_iff₀ (sq_pos_of_pos haStar)).mp hceil).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ haStar.le hPromise 2) (by positivity))
  refine ⟨naive_amplification_budget_support X hX start B, ?_,
    naive_amplification_budget_bound aStar haStar (hPromise.trans haOne)⟩
  exact (naive_capped_amplification_trace_distance X hX start B ha).trans
    (naive_amplification_timeout_le (a ^ 2) (sq_nonneg _) hpOne B hB)

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
