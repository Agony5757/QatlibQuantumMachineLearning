/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ControlledCompilation
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.EstimationParameterRange
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ObservedControlled

@[expose] public section

/-!
# Error and dimension ranges with adaptive controlled queries

The forward estimation bound for the strict error guarantee of
[TangWright2025], Problem 1.1 and Theorem 1.5, transports to the finite
measured controlled model. The query budget is preserved when compiling
the measurement histories and then when removing control. The midpoint
still gives a zero-query counterexample above error one half.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AmpInvReqTang26.AccessModel

section ObservedContracts

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- Compile the finite measured controlled estimator with the original
success event and the same worst-case query budget. -/
theorem observed_controlled_estimation_contract (P : ObservedCircuit ((I × Bool) × W))
    (hP : observedWellFormed P) (ψ : QState ((I × Bool) × W)) (hψ : Normalized ψ)
    (start : I) (good : I → Bool) (n : ℕ) (eps : ℝ)
    (label : Bool → List (ℕ × ℕ) → (I × Bool) × W → ℝ)
    (hEstimate : ∀ X : Matrix I I ℂ, Xᴴ * X = 1 →
      (∀ p ∈ observedQueryVisits (preparationQuery (controlledDataOracle X)) P ψ,
        n ≤ p.1 → p.2 = 0) ∧
      0.99 ≤ observedBornScore (preparationQuery (controlledDataOracle X)) P ψ
        (fun b hist x => if |label b hist x - preparationAmplitude start good X| < eps then 1 else 0)) :
    ∃ (anc : ℕ) (Alg : PreparationAlgorithm I (Bool × Fin anc)),
      Alg.start = start ∧ Alg.goodData = good ∧ QueryCount (controlledPreparationCircuit Alg n) = n ∧
      SolvesControlledEstimation Alg n eps := by
  obtain ⟨anc, Alg, hstart, hgood, hcount, hRead⟩ :=
    observed_controlled_preparation_readout P hP ψ hψ start good n label
  refine ⟨anc, Alg, hstart, hgood, hcount, ?_⟩
  intro X hX
  obtain ⟨hcap, hMass⟩ := hEstimate X hX
  have h := hRead X hX hcap
    (fun a => if |a - preparationAmplitude start good X| < eps then 1 else 0)
  rw [← h] at hMass
  rw [hstart, hgood]
  simpa only [ite_mul, one_mul, zero_mul] using hMass

/-- A single halt with constant midpoint readout makes no queries and
meets the strict error condition with probability one above one half. -/
theorem observed_controlled_midpoint_estimator (ψ : QState ((I × Bool) × W))
    (hψ : Normalized ψ) (start : I) (good : I → Bool) (eps : ℝ) (heps : 1 / 2 < eps) :
    ∃ (P : ObservedCircuit ((I × Bool) × W))
      (label : Bool → List (ℕ × ℕ) → (I × Bool) × W → ℝ),
      observedWellFormed P ∧ ∀ X : Matrix I I ℂ, Xᴴ * X = 1 →
        observedQueryVisits (preparationQuery (controlledDataOracle X)) P ψ = [] ∧
        observedBornScore (preparationQuery (controlledDataOracle X)) P ψ
          (fun b hist x => if |label b hist x - preparationAmplitude start good X| < eps then 1 else 0) = 1 := by
  let P : ObservedCircuit ((I × Bool) × W) := .halt true
  refine ⟨P, fun _ _ _ => 1 / 2, trivial, ?_⟩
  intro X hX
  refine ⟨rfl, ?_⟩
  obtain ⟨ha0, ha1⟩ := preparationAmplitude_bounds start good X hX
  have herr : |(1 / 2 : ℝ) - preparationAmplitude start good X| < eps :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have herr' : |(2 : ℝ)⁻¹ - preparationAmplitude start good X| < eps := by
    simpa only [one_div] using herr
  simpa [P, observedBornScore, observedTraces, herr', Normalized] using hψ

end ObservedContracts

/-- The forward estimation lower bound through strict error one half
holds for fixed genuine controlled forward words. Strict decontrol is
performed with phase order one larger than the query budget. -/
theorem controlled_estimation_lower_bound_at_most_half :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d anc : ℕ) (eps : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin (2 * d)) (Bool × Fin anc)) (hd : 0 < d),
        0 < eps → eps ≤ 1 / 2 →
        Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
        Alg.goodData = (fun i => decide (i.val < d)) →
        SolvesControlledEstimation Alg n eps →
        c * min ((2 * d : ℕ) : ℝ) (1 / eps ^ 2) ≤ (n : ℝ) := by
  obtain ⟨c, hc, hForward⟩ := forward_estimation_lower_bound_at_most_half
  refine ⟨c, hc, ?_⟩
  intro d anc eps n Alg hd he hHalf hstart hgood hEstimate
  obtain ⟨compiled⟩ := finite_phase_forward_decontrol (Fin (2 * d)) (Fin anc) Alg n (n + 1) (by omega)
  exact hForward d compiled.anc eps n compiled.forward hd he hHalf
    (compiled.start_eq.trans hstart) (compiled.good_eq.trans hgood)
      (decontrolled_solves_estimation compiled eps hEstimate)

/-- **Theorem 1.5** of [TangWright2025] with finite adaptive measurement
and genuine controlled forward access for all even dimensions and all
positive strict additive errors through one half. The hypotheses refer
only to the original observed circuit and its readout. -/
theorem observed_controlled_estimation_lower_bound_at_most_half :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d anc : ℕ) (eps : ℝ) (n : ℕ) (hd : 0 < d)
        (P : ObservedCircuit ((Fin (2 * d) × Bool) × Fin anc)) (hP : observedWellFormed P)
        (ψ : QState ((Fin (2 * d) × Bool) × Fin anc)) (hψ : Normalized ψ)
        (label : Bool → List (ℕ × ℕ) → (Fin (2 * d) × Bool) × Fin anc → ℝ),
        0 < eps → eps ≤ 1 / 2 →
        let start : Fin (2 * d) := ⟨0, by omega⟩
        let good : Fin (2 * d) → Bool := fun i => decide (i.val < d)
        (∀ X : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ, Xᴴ * X = 1 →
          (∀ p ∈ observedQueryVisits (preparationQuery (controlledDataOracle X)) P ψ,
            n ≤ p.1 → p.2 = 0) ∧
          0.99 ≤ observedBornScore (preparationQuery (controlledDataOracle X)) P ψ
            (fun b hist x => if |label b hist x - preparationAmplitude start good X| < eps then 1 else 0)) →
        c * min ((2 * d : ℕ) : ℝ) (1 / eps ^ 2) ≤ (n : ℝ) := by
  obtain ⟨c, hc, hFixed⟩ := controlled_estimation_lower_bound_at_most_half
  refine ⟨c, hc, ?_⟩
  intro d anc eps n hd P hP ψ hψ label he hhalf
  dsimp only
  intro hEstimate
  let start : Fin (2 * d) := ⟨0, by omega⟩
  let good : Fin (2 * d) → Bool := fun i => decide (i.val < d)
  obtain ⟨m, Alg, hstart, hgood, _, hSolve⟩ :=
    observed_controlled_estimation_contract P hP ψ hψ start good n eps label hEstimate
  exact hFixed d m eps n Alg hd he hhalf hstart hgood hSolve

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
