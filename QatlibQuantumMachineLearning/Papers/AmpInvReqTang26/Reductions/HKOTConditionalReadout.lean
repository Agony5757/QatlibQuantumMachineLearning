/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRecordUpdate
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTProjectiveMetric
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTConfidence
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript

@[expose] public section

/-!
# Confidence amplification conditional on the previous record

Algorithm 1 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
chooses its effective oracle from its previous observations. For any
finite law of those observations, fresh independent copies of the base
experiment conditional on that history give the source coarse tolerance.
This argument takes the raw base experiment's constant probability as input.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript (jointLaw)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {D : ℕ}

/-- Only coarse observations strictly before j can change the estimate used at j. -/
theorem hkot_record_estimate_congr (a b : ℕ → Matrix.unitaryGroup (Fin D) ℂ) (j : ℕ)
    (hab : ∀ k < j, a k = b k) :
    hkotRecordEstimate a j = hkotRecordEstimate b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlast := hab j (Nat.lt_succ_self j)
    have hprefix := ih (fun k hk => hab k (Nat.lt_trans hk (Nat.lt_succ_self j)))
    let root (U : Matrix.unitaryGroup (Fin D) ℂ) : Matrix.unitaryGroup (Fin D) ℂ :=
      let u := hkotUpdate U.val U.property (2 ^ j) (by positivity)
      ⟨u.root, u.root_unitary⟩
    exact congrArg₂ (· * ·) (congrArg root hlast) hprefix

/-- A central observation is selected using the projective distance of the recorded
unitary estimates and the source base tolerance 1/600. -/
noncomputable def hkotCoarseObservation {N : ℕ}
    (estimate : Fin N → Matrix.unitaryGroup (Fin D) ℂ) (fallback : Fin N) :
    Matrix.unitaryGroup (Fin D) ℂ :=
  @hkotCenter _ (hkotProjectiveMetric D) N estimate (1 / 600) fallback

/-- Proposition 2.4 gives a conditional probability bound for the actual projective
coarse tolerance 1/200 under independent repetitions at a fixed previous history. -/
theorem hkot_coarse_observation_failure {A : Type*} [Fintype A] [DecidableEq A]
    (base : FinDist A) (estimate : A → Matrix.unitaryGroup (Fin D) ℂ)
    (target : Matrix.unitaryGroup (Fin D) ℂ) {N : ℕ} (fallback : Fin N)
    (hbase : (51 / 100 : ℝ) ≤
      eventMass base (fun x => projectiveOperatorError target.val (estimate x).val ≤ 1 / 600)) :
    eventMass (independent (fun _ : Fin N => base)) (fun record =>
      ¬ projectiveOperatorError target.val (hkotCoarseObservation (fun k => estimate (record k))
        fallback).val ≤ 1 / 200) ≤ Real.exp (-(N : ℝ) / 20000) := by
  let m := hkotProjectiveMetric D
  have hbase' : (51 / 100 : ℝ) ≤ eventMass base (fun x =>
      @Dist.dist _ m.toDist (estimate x) target ≤ 1 / 600) := by
    change (51 / 100 : ℝ) ≤ eventMass base (fun x =>
      projectiveOperatorError (estimate x).val target.val ≤ 1 / 600)
    simp_rw [projective_operator_error_comm _ target.val]
    exact hbase
  have h := @hkot_confidence_tail _ _ m _ _ base estimate target (1 / 600) N fallback hbase'
  change eventMass (independent (fun _ : Fin N => base)) (fun record =>
    3 * (1 / 600 : ℝ) < projectiveOperatorError
      (hkotCoarseObservation (fun k => estimate (record k)) fallback).val target.val) ≤ _ at h
  rw [show 3 * (1 / 600 : ℝ) = 1 / 200 by norm_num] at h
  simpa only [not_le, projective_operator_error_comm target.val] using h

/-- Mixing the history-dependent repeated experiments preserves the same uniform
failure bound. The target at each history can be its actual powered residual. -/
theorem hkot_conditional_observation_failure {H A : Type} [Fintype H] [Fintype A] [DecidableEq A]
    (history : FinDist H) (base : H → FinDist A)
    (estimate : H → A → Matrix.unitaryGroup (Fin D) ℂ)
    (target : H → Matrix.unitaryGroup (Fin D) ℂ) {N : ℕ} (fallback : Fin N)
    (hbase : ∀ h, (51 / 100 : ℝ) ≤ eventMass (base h)
      (fun x => projectiveOperatorError (target h).val (estimate h x).val ≤ 1 / 600)) :
    eventMass (jointLaw history (fun h => independent (fun _ : Fin N => base h))) (fun pair : H × (Fin N → A) =>
      ¬ projectiveOperatorError (target pair.1).val
        (hkotCoarseObservation (fun k => estimate pair.1 (pair.2 k)) fallback).val ≤ 1 / 200)
        ≤ Real.exp (-(N : ℝ) / 20000) := by
  let p (h : H) : FinDist (Fin N → A) := independent (fun _ : Fin N => base h)
  let bad (h : H) (r : Fin N → A) :=
    ¬ projectiveOperatorError (target h).val
      (hkotCoarseObservation (fun k => estimate h (r k)) fallback).val ≤ 1 / 200
  change eventMass (jointLaw history p) (fun pair => bad pair.1 pair.2) ≤ _
  have hmix : eventMass (jointLaw history p) (fun pair => bad pair.1 pair.2) =
      ∑ h, history.prob h * eventMass (p h) (bad h) := by
    simp only [eventMass, Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    change (if bad h r then history.prob h * (p h).prob r else 0) =
      history.prob h * (if bad h r then (p h).prob r else 0)
    by_cases hb : bad h r <;> simp [hb]
  rw [hmix]
  calc
    _ ≤ ∑ h, history.prob h * Real.exp (-(N : ℝ) / 20000) := by
      apply Finset.sum_le_sum
      intro h _
      exact mul_le_mul_of_nonneg_left
        (hkot_coarse_observation_failure (base h) (estimate h) (target h) fallback (hbase h))
        (history.nonneg h)
    _ = _ := by rw [← Finset.sum_mul, history.sum_one, one_mul]

end Qatlib.Papers.AmpInvReqTang26.Reductions
