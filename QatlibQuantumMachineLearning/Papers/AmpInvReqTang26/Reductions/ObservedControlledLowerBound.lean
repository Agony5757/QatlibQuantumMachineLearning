/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.CompiledControlledLowerBound
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ObservedControlled

@[expose] public section

/-!
# Lower bounds for finite adaptive controlled preparation algorithms

The controlled-access extension of Theorems 1.4 and 1.5 of
[TangWright2025] also applies when a finite circuit adapts to intermediate
measurements. We compile to a fixed controlled word without changing the
data output or the estimate distribution. The fixed-word lower bounds
then use the strict finite-phase decontrol of Remark 3.5.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.AccessModel

/-- **Theorem 1.4** of [TangWright2025] with finite adaptive measurement
and genuine controlled forward access. The budget is required only on
the source amplitude promise, and the original trace-distance contract
is imposed on the actual reduced output. -/
theorem theorem1_4_observed_controlled_amplification :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (d anc : ℕ) (aStar : ℝ) (n : ℕ) (hd : 0 < d)
        (P : ObservedCircuit ((Fin (2 * d) × Bool) × Fin anc)) (hP : observedWellFormed P)
        (ψ : QState ((Fin (2 * d) × Bool) × Fin anc)) (hψ : Normalized ψ),
        0 < aStar → aStar < 0.125 → 8 * C < ((2 * d : ℕ) : ℝ) →
        let start : Fin (2 * d) := ⟨0, by omega⟩
        let good : Fin (2 * d) → Bool := fun i => decide (i.val < d)
        (∀ X : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ, Xᴴ * X = 1 →
          aStar ≤ preparationAmplitude start good X → 0 < preparationAmplitude start good X →
          (∀ p ∈ observedQueryVisits (preparationQuery (controlledDataOracle X)) P ψ,
            n ≤ p.1 → p.2 = 0) ∧
          (observedControlledOutput X P ψ -
            Matrix.vecMulVec (preparationGoodVector start good X)
              (star (preparationGoodVector start good X))).traceNorm / 2 ≤ 0.01) →
        c * min ((2 * d : ℕ) : ℝ) (1 / aStar ^ 2) ≤ (n : ℝ) := by
  obtain ⟨c, C, hc, hC, hFixed⟩ := controlled_forward_amplification_lower_bound
  refine ⟨c, C, hc, hC, ?_⟩
  intro d anc aStar n hd P hP ψ hψ ha hsmall hlarge
  dsimp only
  intro hAmplify
  let start : Fin (2 * d) := ⟨0, by omega⟩
  let good : Fin (2 * d) → Bool := fun i => decide (i.val < d)
  obtain ⟨m, Alg, hstart, hgood, _, hOutput⟩ :=
    observed_controlled_preparation_output P hP ψ hψ start good n
  apply hFixed d m aStar n Alg hd ha hsmall hlarge hstart hgood
  intro X hX
  rw [hstart, hgood]
  intro haStar haPos
  obtain ⟨hcap, herr⟩ := hAmplify X hX haStar haPos
  rw [hOutput X hX hcap]
  exact herr

/-- **Theorem 1.5** of [TangWright2025] with finite adaptive measurement
and genuine controlled forward access. The estimate retains the label
assigned to its original terminal flag, measurement history and basis readout. -/
theorem theorem1_5_observed_controlled_estimation :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (d anc : ℕ) (eps : ℝ) (n : ℕ) (hd : 0 < d)
        (P : ObservedCircuit ((Fin (2 * d) × Bool) × Fin anc)) (hP : observedWellFormed P)
        (ψ : QState ((Fin (2 * d) × Bool) × Fin anc)) (hψ : Normalized ψ)
        (label : Bool → List (ℕ × ℕ) → (Fin (2 * d) × Bool) × Fin anc → ℝ),
        0 < eps → eps < 0.025 → 8 * C < ((2 * d : ℕ) : ℝ) →
        let start : Fin (2 * d) := ⟨0, by omega⟩
        let good : Fin (2 * d) → Bool := fun i => decide (i.val < d)
        (∀ X : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ, Xᴴ * X = 1 →
          (∀ p ∈ observedQueryVisits (preparationQuery (controlledDataOracle X)) P ψ,
            n ≤ p.1 → p.2 = 0) ∧
          0.99 ≤ observedBornScore (preparationQuery (controlledDataOracle X)) P ψ
            (fun b hist x => if |label b hist x - preparationAmplitude start good X| < eps then 1 else 0)) →
        c * min ((2 * d : ℕ) : ℝ) (1 / eps ^ 2) ≤ (n : ℝ) := by
  obtain ⟨c, C, hc, hC, hFixed⟩ := controlled_forward_estimation_lower_bound
  refine ⟨c, C, hc, hC, ?_⟩
  intro d anc eps n hd P hP ψ hψ label he hsmall hlarge
  dsimp only
  intro hEstimate
  let start : Fin (2 * d) := ⟨0, by omega⟩
  let good : Fin (2 * d) → Bool := fun i => decide (i.val < d)
  obtain ⟨m, Alg, hstart, hgood, _, hRead⟩ :=
    observed_controlled_preparation_readout P hP ψ hψ start good n label
  apply hFixed d m eps n Alg hd he hsmall hlarge hstart hgood
  intro X hX
  obtain ⟨hcap, hMass⟩ := hEstimate X hX
  have h := hRead X hX hcap
    (fun a => if |a - preparationAmplitude start good X| < eps then 1 else 0)
  change 0.99 ≤ observedBornScore (preparationQuery (controlledDataOracle X)) P ψ
    (fun b hist x => if |label b hist x - preparationAmplitude start good X| < eps then 1 else 0) at hMass
  rw [← h] at hMass
  rw [hstart, hgood]
  simpa only [ite_mul, one_mul, zero_mul] using hMass

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
