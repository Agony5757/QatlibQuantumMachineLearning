/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.NaiveAmplificationTrial
public import Qatlib.Concepts.Probability.Distributions.FairRandomBits.GeometricRetry

@[expose] public section

/-!
# Query cost of naive forward amplification

In [TangWright2025], Section 1, a failed flag measurement causes a fresh
preparation and a successful one returns the prepared good factor. The
retry law uses the Born probabilities and actual paid query counts of
the measured preparation word. At positive amplitude it terminates
almost surely, with expected query count `1/a^2`. At amplitudes strictly
between zero and one there is no finite worst-case query count.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.FairRandomBits.GeometricRetry
open Qatlib.Concepts.StoppingCore.BranchCostCore
open Qatlib.Concepts.StoppingCore.BranchCostCore.GeneralExecution
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open scoped ENNReal

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A failure discards the old trial and restarts from its fresh input.
Both receipts are charged with the query count of the corresponding
observed terminal branch. -/
def naiveAmplificationRetry (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) :
    Unit → PMF ((Bool ⊕ Unit) × ℕ) :=
  branchRetryNext (naiveAmplificationCoin X hX start)
    (naiveAmplificationOutcome X start true).queries
    (naiveAmplificationOutcome X start false).queries

/-- The paid query count at the first success is geometrically distributed
with success probability equal to the actual squared amplitude. -/
theorem naive_amplification_first_success (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (n : ℕ) :
    let p := preparationAmplitude start (fun z => !z.2) X ^ 2
    branchHaltJoint (naiveAmplificationRetry X hX start) (.inr ()) true (n + 1) =
      (ENNReal.ofReal (1 - p)) ^ n * ENNReal.ofReal p := by
  let coin := naiveAmplificationCoin X hX start
  have h := branch_cost_geometric_retry_exact_receipt coin 1 1 (by omega) (by omega) n
  simpa only [coin, naiveAmplificationRetry, naiveAmplificationOutcome, Nat.mul_one,
    naive_amplification_coin_false, naive_amplification_coin_true] using h

/-- On every positive-amplitude source input the repeat-until-success
algorithm never runs forever with positive probability. Its expected
number of actual forward oracle calls is exactly `1/a^2`. -/
theorem naive_amplification_expected_queries (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (ha : 0 < preparationAmplitude start (fun z => !z.2) X) :
    let a := preparationAmplitude start (fun z => !z.2) X
    generalNeverMass (branchClockNext (naiveAmplificationRetry X hX start))
      (branchClockEmbed (.inr ())) = 0 ∧
    generalUnboundedTime (branchClockNext (naiveAmplificationRetry X hX start))
      (branchClockEmbed (.inr ())) = ENNReal.ofReal (1 / a ^ 2) := by
  let a := preparationAmplitude start (fun z => !z.2) X
  let coin := naiveAmplificationCoin X hX start
  have ht : coin true = ENNReal.ofReal (a ^ 2) := naive_amplification_coin_true X hX start
  have hp : 0 < coin true := ht.symm ▸ ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)
  have h := branch_cost_geometric_retry_expected_paid_cost coin 1 1 (by omega) (by omega) hp
  refine ⟨h.1, ?_⟩
  have hsum : coin false + coin true = 1 := by simpa only [tsum_bool] using coin.tsum_coe
  calc
    _ = 1 + coin false / coin true := by
      change generalUnboundedTime (branchClockNext (branchRetryNext coin 1 1))
        (branchClockEmbed (.inr ())) = _
      simpa only [Nat.cast_one, one_mul] using h.2
    _ = coin true / coin true + coin false / coin true := by
      rw [ENNReal.div_self hp.ne' (coin.apply_ne_top true)]
    _ = 1 / coin true := by rw [← ENNReal.add_div, add_comm (coin true), hsum]
    _ = ENNReal.ofReal (1 / a ^ 2) := by
      rw [ht, ENNReal.ofReal_div_of_pos (sq_pos_of_pos ha), ENNReal.ofReal_one]

/-- With a noncertain nonzero success probability, each positive query
count has a strictly positive probability of being the first successful
count. The protocol therefore has unbounded worst-case query cost. -/
theorem naive_amplification_no_finite_worst_case (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (ha : 0 < preparationAmplitude start (fun z => !z.2) X)
    (haOne : preparationAmplitude start (fun z => !z.2) X < 1) (n : ℕ) :
    0 < branchHaltJoint (naiveAmplificationRetry X hX start) (.inr ()) true (n + 1) := by
  rw [naive_amplification_first_success]
  have haSq : preparationAmplitude start (fun z => !z.2) X ^ 2 < 1 := by
    have h := pow_lt_pow_left₀ haOne ha.le (show (2 : ℕ) ≠ 0 by omega)
    simpa using h
  exact ENNReal.mul_pos (pow_ne_zero n (ENNReal.ofReal_pos.mpr (sub_pos.mpr haSq)).ne')
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)).ne'

/-- The run stopped after at most `B` trials has no receipt, including a
pending one, whose paid query count exceeds `B`. -/
theorem naive_amplification_budget_support (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (B : ℕ)
    (cfg : Bool ⊕ Unit) (k : ℕ) (hk : B < k) :
    branchCostRun (naiveAmplificationRetry X hX start) B (.inr ()) (cfg, k) = 0 := by
  induction B generalizing k with
  | zero =>
    simp [branchCostRun, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.ret,
      PMF.pure_apply, Prod.mk.injEq, (Nat.ne_of_gt hk)]
  | succ B ih =>
    rw [branchCostRun_point]
    apply ENNReal.tsum_eq_zero.mpr
    rintro ⟨next, cost⟩
    by_cases hcost : cost = 1
    · subst cost
      rw [ite_eq_left (show 1 ≤ k by omega)]
      cases next with
      | inl b =>
        rw [branchCostRun_halted]
        simp [PMF.pure_apply, Prod.mk.injEq, show k - 1 ≠ 0 by omega]
      | inr u =>
        cases u
        rw [ih (k - 1) (by omega), mul_zero]
    · have hzero : naiveAmplificationRetry X hX start () (next, cost) = 0 := by
        simp [naiveAmplificationRetry, naiveAmplificationOutcome, branchRetryNext,
          PMF.map_apply, tsum_fintype, hcost]
      rw [hzero, zero_mul]

/-- The success probability by a budget of `B` fresh preparations is
`1-(1-a^2)^B`, computed from the actual finite receipt law. -/
theorem naive_amplification_success_by_budget (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (B : ℕ) :
    let p := preparationAmplitude start (fun z => !z.2) X ^ 2
    (∑ k ∈ Finset.range B,
      branchCostRun (naiveAmplificationRetry X hX start) B (.inr ()) (.inl true, k + 1)) =
        ENNReal.ofReal (1 - (1 - p) ^ B) := by
  let a := preparationAmplitude start (fun z => !z.2) X
  let p := a ^ 2
  let coin := naiveAmplificationCoin X hX start
  have ha := preparationAmplitude_bounds start (fun z => !z.2) X hX
  have hp : 0 ≤ p := sq_nonneg a
  have hq : 0 ≤ 1 - p := by
    have hle := pow_le_pow_left₀ ha.1 ha.2 2
    simpa [p, a] using sub_nonneg.mpr hle
  have hrs : ∀ k ∈ Finset.range B,
      branchCostRun (naiveAmplificationRetry X hX start) B (.inr ()) (.inl true, k + 1) =
        ENNReal.ofReal ((1 - p) ^ k * p) := by
    intro k hk
    have hfit : k + 1 ≤ B := by have := Finset.mem_range.mp hk; omega
    have hStable :
        branchCostRun (naiveAmplificationRetry X hX start) B (.inr ()) (.inl true, k + 1) =
          branchHaltJoint (naiveAmplificationRetry X hX start) (.inr ()) true (k + 1) :=
      branchCostRun_stable _ (branchRetry_positive coin 1 1 (by omega) (by omega))
        (.inr ()) true (k + 1) B hfit
    rw [hStable, naive_amplification_first_success, ENNReal.ofReal_mul (pow_nonneg hq k),
      ENNReal.ofReal_pow hq]
  rw [Finset.sum_congr rfl hrs, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (pow_nonneg hq k) hp)]
  congr 1
  clear hrs
  induction B with
  | zero => simp [p]
  | succ B ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Every first-success receipt carries the exact desired data state,
obtained by normalizing the accepted physical branch of its fresh
one-query trial. -/
theorem naive_amplification_first_success_output (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool)
    (ha : 0 < preparationAmplitude start (fun z => !z.2) X) (n : ℕ) :
    let a := preparationAmplitude start (fun z => !z.2) X
    branchHaltJoint (naiveAmplificationRetry X hX start) (.inr ()) true (n + 1) =
      (ENNReal.ofReal (1 - a ^ 2)) ^ n * ENNReal.ofReal (a ^ 2) ∧
    ConditionalState (naiveAmplificationOutcome X start true).state =
      some (TensorState (fun i => X (i, false) start / (a : ℂ))
        (Qatlib.Foundations.PureStateMath.Ket false)) :=
  ⟨naive_amplification_first_success X hX start n, naive_amplification_trial_success_state X start ha⟩

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
