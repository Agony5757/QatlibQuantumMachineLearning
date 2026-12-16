/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AdaptiveForwardPadding
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AmplificationLowerBound

@[expose] public section

/-!
# Amplification lower bound with finite adaptive queries

The proof of Theorem 1.4 in [TangWright2025] replaces a promised
worst-case query bound by a fixed word with that many forward queries.
This module applies the fixed-word lower bound to the compiled
finite adaptive algorithm.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.AccessModel

/-- **Theorem 1.4** of [TangWright2025] for a finite adaptive forward
amplification algorithm. The query budget need hold only on unitary
inputs meeting the good-amplitude promise. -/
theorem theorem1_4_observed_forward_amplification :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (d anc : ℕ) (aStar : ℝ) (n : ℕ) (hd : 0 < d)
        (P : ObservedCircuit (Fin (2 * d) × Fin anc)) (hP : observedWellFormed P)
        (ψ : QState (Fin (2 * d) × Fin anc)) (hψ : Normalized ψ),
        0 < aStar → aStar < 0.125 → 8 * C < ((2 * d : ℕ) : ℝ) →
        let start : Fin (2 * d) := ⟨0, by omega⟩
        let good : Fin (2 * d) → Bool := fun i => decide (i.val < d)
        (∀ X : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ, Xᴴ * X = 1 →
          aStar ≤ preparationAmplitude start good X → 0 < preparationAmplitude start good X →
          (∀ p ∈ observedQueryVisits (preparationQuery X) P ψ, n ≤ p.1 → p.2 = 0) ∧
          (observedPreparationOutput X P ψ -
            Matrix.vecMulVec (preparationGoodVector start good X)
              (star (preparationGoodVector start good X))).traceNorm / 2 ≤ 0.01) →
        c * min ((2 * d : ℕ) : ℝ) (1 / aStar ^ 2) ≤ (n : ℝ) := by
  obtain ⟨c, C, hc, hC, hFixed⟩ := theorem1_4_forward_amplification
  refine ⟨c, C, hc, hC, ?_⟩
  intro d anc aStar n hd P hP ψ hψ ha hsmall hlarge
  dsimp only
  intro hAmplify
  let start : Fin (2 * d) := ⟨0, by omega⟩
  let good : Fin (2 * d) → Bool := fun i => decide (i.val < d)
  obtain ⟨m, Alg, hstart, hgood, hAlg⟩ :=
    observed_amplification_preparation_contract P hP ψ hψ start good n aStar hAmplify
  exact hFixed d m aStar n Alg hd ha hsmall hlarge hstart hgood hAlg

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
