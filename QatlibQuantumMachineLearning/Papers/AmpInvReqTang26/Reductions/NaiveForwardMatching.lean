/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AmplificationParameterRange
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.NaiveObservedAmplification
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.ObservedRelabel

@[expose] public section

/-!
# Large-dimension matching of the naive forward-query bounds

In [TangWright2025], Section 1.1, the forward-query lower bounds match
naive preparation and measurement when dimension is large. The capped
amplification circuit implements the same trace-distance guarantee in
the fixed-budget preparation model.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.AmpInvReqTang26.AccessModel

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Compile the explicit measured capped retry to an ordinary forward
word with the fixed budget and the original trace-distance contract. -/
theorem naive_amplification_fixed_word (start : I × Bool) (aStar : ℝ) (ha : 0 < aStar) :
    ∃ (anc : ℕ) (Alg : PreparationAlgorithm (I × Bool) (Fin anc)),
      Alg.start = start ∧ Alg.goodData = (fun z => !z.2) ∧
      SolvesAmplification Alg (naiveAmplificationBudget aStar) aStar := by
  let B := naiveAmplificationBudget aStar
  let e := (Equiv.prodUnique (I × Bool) Unit).symm
  let R := naiveCappedObservedCircuit start B
  let P := relabelObserved e R
  let ψ := relabelState e (Qatlib.Foundations.PureStateMath.Ket start)
  have hP : observedWellFormed P := relabelObserved_wellFormed e R
    (naive_capped_observed_well_formed start B)
  have hψ : Normalized ψ := normalized_relabelState e (normalized_ket start)
  have hPBudget : observedQueryBudget P ≤ B := by
    rw [show observedQueryBudget P = observedQueryBudget R from relabelObserved_budget e R]
    exact naive_capped_observed_query_bound start B
  refine observed_amplification_preparation_contract P hP ψ hψ start (fun z => !z.2) B aStar ?_
  intro X hX hPromise hapos
  refine ⟨?_, ?_⟩
  · intro visit hv hToo
    have hLt := observedQueryVisits_lt_budget (preparationQuery X) P ψ visit hv
    omega
  · have hQuery : relabelGate e X = preparationQuery (A := Unit) X := by
      ext ⟨i, u⟩ ⟨j, w⟩
      cases u
      cases w
      simp [e, relabelGate, Matrix.reindex_apply, preparationQuery]
    have hTraces := relabelObserved_traces e X R (Qatlib.Foundations.PureStateMath.Ket start)
    rw [hQuery] at hTraces
    have hOutput : observedPreparationOutput X P ψ = naiveCappedAmplificationOutput X hX start B := by
      ext i j
      have h := naive_capped_observed_output X hX start B hapos i j
      simp only [observedPreparationOutput, Fintype.sum_unique, observedOutputEntry, P, ψ,
        hTraces, List.map_map, Function.comp_def, relabelObservedTrace, relabelState_apply]
      exact h
    rw [hOutput]
    exact (naive_amplification_fixed_budget_accuracy X hX start aStar ha hPromise).2.1

/-- The same fixed-budget forward amplifier in the computational
encoding used by the query lower bound. -/
theorem naive_amplification_source_fixed_word (d : ℕ) (hd : 0 < d)
    (aStar : ℝ) (ha : 0 < aStar) :
    ∃ (anc : ℕ) (Alg : PreparationAlgorithm (Fin (2 * d)) (Fin anc)),
      Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) ∧
      Alg.goodData = (fun i => decide (i.val < d)) ∧
      SolvesAmplification Alg (naiveAmplificationBudget aStar) aStar := by
  let e := sourceFlagEncoding d
  obtain ⟨anc, Alg, hs, hg, hsolves⟩ :=
    naive_amplification_fixed_word ((⟨0, hd⟩ : Fin d), false) aStar ha
  refine ⟨anc, relabelPreparationAlgorithm e Alg, ?_, ?_,
    relabel_solves_amplification e Alg _ aStar hsolves⟩
  · change e Alg.start = _
    rw [hs]
    exact source_flag_encoding_zero hd
  · funext i
    change Alg.goodData (e.symm i) = _
    rw [hg]
    have h := source_flag_encoding_good (e.symm i)
    change decide ((e (e.symm i)).val < d) = !(e.symm i).2 at h
    rw [e.apply_symm_apply] at h
    exact h.symm

/-- In the regime `D ≥ 1/aStar^2`, the forward amplification lower
bound and the explicit capped witness have the same query scaling
in the same preparation-oracle model. -/
theorem naive_amplification_large_dimension_matching :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (aStar : ℝ) (hd : 1 < d), 0 < aStar → aStar ≤ 1 →
        1 / aStar ^ 2 ≤ ((2 * d : ℕ) : ℝ) →
        ((naiveAmplificationBudget aStar : ℝ) ≤ 101 / aStar ^ 2) ∧
        (∃ (anc : ℕ) (Alg : PreparationAlgorithm (Fin (2 * d)) (Fin anc)),
          Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) ∧
          Alg.goodData = (fun i => decide (i.val < d)) ∧
          SolvesAmplification Alg (naiveAmplificationBudget aStar) aStar) ∧
        (∀ (anc n : ℕ) (Alg : PreparationAlgorithm (Fin (2 * d)) (Fin anc)),
          Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
          Alg.goodData = (fun i => decide (i.val < d)) →
          SolvesAmplification Alg n aStar → c * (1 / aStar ^ 2) ≤ (n : ℝ)) := by
  obtain ⟨c, hc, hLower⟩ := forward_amplification_lower_bound_full_promise
  refine ⟨c, hc, ?_⟩
  intro d aStar hd ha haOne hLarge
  refine ⟨naive_amplification_budget_bound aStar ha haOne,
    naive_amplification_source_fixed_word d (by omega) aStar ha, ?_⟩
  intro anc n Alg hs hg hsolves
  have h := hLower d anc aStar n Alg hd ha haOne hs hg hsolves
  rwa [min_eq_right hLarge] at h

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
