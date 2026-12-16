/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTConditionalReadout
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRecordMoment

@[expose] public section

/-!
# The adaptive finite law of the tomography bootstrap

Algorithm 1 in
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
uses a finite sequence of coarse observations. At each stage the previous
record determines the known estimate and hence the powered residual on
which fresh repetitions of the base experiment are run. This module
constructs the adaptive record law from those conditional experiments
and derives the squared projective error of its final estimate.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono)
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.JointTranscript (jointLaw)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- A history of length j stores one tuple of fresh base outcomes for every prior stage. -/
def HKOTHistory (A : Type) (N : ℕ → ℕ) : ℕ → Type
  | 0 => PUnit
  | j + 1 => HKOTHistory A N j × (Fin (N j) → A)

/-- A finite base alphabet gives finite history spaces. -/
instance {A : Type} [Fintype A] (N : ℕ → ℕ) (j : ℕ) : Fintype (HKOTHistory A N j) := by
  induction j with
  | zero => change Fintype PUnit; infer_instance
  | succ j ih =>
    change Fintype (HKOTHistory A N j × (Fin (N j) → A))
    letI : Fintype (HKOTHistory A N j) := ih
    infer_instance

/-- Equality of histories is decidable when equality of base outcomes is decidable. -/
instance {A : Type} [DecidableEq A] (N : ℕ → ℕ) (j : ℕ) :
    DecidableEq (HKOTHistory A N j) := by
  induction j with
  | zero => change DecidableEq PUnit; infer_instance
  | succ j ih =>
    change DecidableEq (HKOTHistory A N j × (Fin (N j) → A))
    letI : DecidableEq (HKOTHistory A N j) := ih
    infer_instance

variable {D : ℕ} {A : Type} (N : ℕ → ℕ) (hN : ∀ j, 0 < N j)

/-- The coarse estimates read from a finite classical history. Entries beyond the history
are filled with identity and are irrelevant by causality. -/
noncomputable def hkotHistoryReadout
    (estimate : ℕ → A → Matrix.unitaryGroup (Fin D) ℂ) :
    (j : ℕ) → HKOTHistory A N j → ℕ → Matrix.unitaryGroup (Fin D) ℂ
  | 0, _, _ => 1
  | j + 1, h, k => if k = j then
      hkotCoarseObservation (fun r => estimate j (h.2 r)) ⟨0, hN j⟩
    else hkotHistoryReadout estimate j h.1 k

/-- Computing the current powered residual from the already observed estimates
produces a unitary target for the next base experiment. -/
noncomputable def hkotHistoryTarget (Z : Matrix.unitaryGroup (Fin D) ℂ)
    (estimate : ℕ → A → Matrix.unitaryGroup (Fin D) ℂ)
    (j : ℕ) (h : HKOTHistory A N j) : Matrix.unitaryGroup (Fin D) ℂ := by
  refine ⟨hkotRecordOracle Z.val (hkotHistoryReadout N hN estimate j h) j, ?_⟩
  unfold hkotRecordOracle
  apply pow_mem
  apply mul_mem Z.property
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mem (hkotRecordEstimate (hkotHistoryReadout N hN estimate j h) j).property

/-- Feed the actual residual of each prefix into the next fresh base experiment.
The output records are joined with their prefixes before any later update. -/
noncomputable def hkotAdaptiveLaw [Fintype A]
    (Z : Matrix.unitaryGroup (Fin D) ℂ)
    (base : ℕ → Matrix.unitaryGroup (Fin D) ℂ → FinDist A)
    (estimate : ℕ → A → Matrix.unitaryGroup (Fin D) ℂ) :
    (j : ℕ) → FinDist (HKOTHistory A N j)
  | 0 => {
      prob := fun _ => 1
      nonneg := fun _ => zero_le_one
      sum_one := by simp [HKOTHistory] }
  | j + 1 =>
    jointLaw (hkotAdaptiveLaw Z base estimate j) (fun h =>
      independent (fun _ : Fin (N j) => base j (hkotHistoryTarget N hN Z estimate j h)))

/-- Extending a finite history preserves the earlier event probability. -/
private theorem joint_event_first {H B : Type} [Fintype H] [Fintype B]
    (μ : FinDist H) (p : H → FinDist B) (S : H → Prop) [hS : DecidablePred S] :
    @eventMass (H × B) _ (jointLaw μ p) (fun h => S h.1) (fun h => hS h.1) =
      eventMass μ S := by
  simp only [eventMass, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hs : S h
  · simp only [hs, ite_true, jointLaw, ← Finset.mul_sum, (p h).sum_one, mul_one]
  · simp [hs]

/-- The actual marginal probability of failure at stage k is bounded by its
own fresh repetitions, regardless of how many later stages are run. -/
theorem hkot_adaptive_stage_failure [Fintype A] [DecidableEq A]
    (Z : Matrix.unitaryGroup (Fin D) ℂ)
    (base : ℕ → Matrix.unitaryGroup (Fin D) ℂ → FinDist A)
    (estimate : ℕ → A → Matrix.unitaryGroup (Fin D) ℂ)
    (hbase : ∀ j target, (51 / 100 : ℝ) ≤ eventMass (base j target)
      (fun x => projectiveOperatorError target.val (estimate j x).val ≤ 1 / 600))
    (k j : ℕ) (hk : k < j) :
    eventMass (hkotAdaptiveLaw N hN Z base estimate j)
      (fun h => ¬ HKOTRecordGood Z.val (hkotHistoryReadout N hN estimate j h) k) ≤
      Real.exp (-((N k : ℕ) : ℝ) / 20000) := by
  induction j with
  | zero => omega
  | succ j ih =>
    let hist := hkotAdaptiveLaw N hN Z base estimate j
    let target := hkotHistoryTarget N hN Z estimate j
    let run (h : HKOTHistory A N j) : FinDist (Fin (N j) → A) :=
      independent (fun _ : Fin (N j) => base j (target h))
    change eventMass (jointLaw hist run) (fun h : HKOTHistory A N (j + 1) =>
      ¬ HKOTRecordGood Z.val (hkotHistoryReadout N hN estimate (j + 1) h) k) ≤ _
    by_cases heq : k = j
    · subst k
      have hbound := hkot_conditional_observation_failure hist (fun h => base j (target h))
        (fun _ => estimate j) target ⟨0, hN j⟩ (fun h => hbase j (target h))
      refine (eventMass_mono (jointLaw hist run) _ _ ?_).trans hbound
      intro h hbad
      have hc := hkot_record_estimate_congr
        (hkotHistoryReadout N hN estimate (j + 1) h)
        (hkotHistoryReadout N hN estimate j h.1) j (by
          intro i hi
          simp [hkotHistoryReadout, ne_of_lt hi])
      have htarget :
          hkotRecordOracle Z.val (hkotHistoryReadout N hN estimate (j + 1) h) j =
            (target h.1).val := by
        change (Z.val * (hkotRecordEstimate (hkotHistoryReadout N hN estimate (j + 1) h) j).valᴴ) ^
            (2 ^ j : ℕ) = _
        rw [hc]
        rfl
      have hobs : hkotHistoryReadout N hN estimate (j + 1) h j =
          hkotCoarseObservation (fun r => estimate j (h.2 r)) ⟨0, hN j⟩ := by
        simp [hkotHistoryReadout]
      unfold HKOTRecordGood at hbad
      rw [htarget, hobs] at hbad
      exact hbad
    · have hlt : k < j := by omega
      have hmarg := joint_event_first hist run
        (fun h => ¬ HKOTRecordGood Z.val (hkotHistoryReadout N hN estimate j h) k)
      refine (eventMass_mono (jointLaw hist run) _ _ ?_).trans (hmarg.le.trans (ih hlt))
      intro h hbad
      have hc := hkot_record_estimate_congr
        (hkotHistoryReadout N hN estimate (j + 1) h)
        (hkotHistoryReadout N hN estimate j h.1) k (by
          intro i hi
          simp [hkotHistoryReadout, ne_of_lt (lt_trans hi hlt)])
      have htarget :
          hkotRecordOracle Z.val (hkotHistoryReadout N hN estimate (j + 1) h) k =
            hkotRecordOracle Z.val (hkotHistoryReadout N hN estimate j h.1) k := by
        unfold hkotRecordOracle
        rw [hc]
      have hobs : hkotHistoryReadout N hN estimate (j + 1) h k =
          hkotHistoryReadout N hN estimate j h.1 k := by
        simp [hkotHistoryReadout, heq]
      unfold HKOTRecordGood at hbad ⊢
      rw [htarget, hobs] at hbad
      exact hbad

/-- The adaptive forward bootstrap has the source squared-error guarantee once its
raw conditional base experiment meets the constant-confidence contract. -/
theorem hkot_adaptive_second_moment [Fintype A] [DecidableEq A] (hD : 0 < D)
    (Z : Matrix.unitaryGroup (Fin D) ℂ)
    (base : ℕ → Matrix.unitaryGroup (Fin D) ℂ → FinDist A)
    (estimate : ℕ → A → Matrix.unitaryGroup (Fin D) ℂ)
    (T : ℕ) (η eps : ℝ) (hη : 0 ≤ η) (hprecision : (1 / 2 : ℝ) ^ T ≤ eps)
    (hbase : ∀ j target, (51 / 100 : ℝ) ≤ eventMass (base j target)
      (fun x => projectiveOperatorError target.val (estimate j x).val ≤ 1 / 600))
    (hbudget : ∀ j ≤ T, Real.exp (-(N j : ℝ) / 20000) ≤ η / (8 * 8 ^ (T - j))) :
    (hkotAdaptiveLaw N hN Z base estimate (T + 1)).expect (fun h =>
      (projectiveOperatorError Z.val
        (hkotRecordEstimate (hkotHistoryReadout N hN estimate (T + 1) h) (T + 1)).val) ^ 2) ≤
      (1 + 32 * η) * eps ^ 2 := by
  refine hkot_actual_record_second_moment hD Z.val Z.property
    (hkotAdaptiveLaw N hN Z base estimate (T + 1))
    (hkotHistoryReadout N hN estimate (T + 1)) T η eps hη hprecision ?_
  intro j
  exact (hkot_adaptive_stage_failure N hN Z base estimate hbase j.val (T + 1) j.isLt).trans
    (hbudget j.val (Nat.le_of_lt_succ j.isLt))

end Qatlib.Papers.AmpInvReqTang26.Reductions
