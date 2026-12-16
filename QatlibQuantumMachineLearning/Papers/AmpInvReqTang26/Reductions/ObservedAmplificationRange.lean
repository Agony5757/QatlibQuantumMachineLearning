/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AmplificationParameterRange
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ControlledCompilation
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ObservedControlled

@[expose] public section

/-!
# Full positive amplification promise with adaptive controlled queries

For the amplification task of [TangWright2025], Problem 1.1 and Theorem
1.4, the finite observed controlled compiler preserves the complete
reduced output on the promised inputs. The strict finite-phase decontrol
then transfers the query lower bound for every positive promise threshold
through one in a good subspace of dimension at least two.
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

/-- Compiling the finite observed controlled word preserves the actual
query budget and the promised trace distance from the ideal good state. -/
theorem observed_controlled_amplification_contract (P : ObservedCircuit ((I × Bool) × W))
    (hP : observedWellFormed P) (ψ : QState ((I × Bool) × W)) (hψ : Normalized ψ)
    (start : I) (good : I → Bool) (n : ℕ) (aStar : ℝ)
    (hAmplify : ∀ X : Matrix I I ℂ, Xᴴ * X = 1 →
      aStar ≤ preparationAmplitude start good X → 0 < preparationAmplitude start good X →
      (∀ p ∈ observedQueryVisits (preparationQuery (controlledDataOracle X)) P ψ,
        n ≤ p.1 → p.2 = 0) ∧
      (observedControlledOutput X P ψ -
        Matrix.vecMulVec (preparationGoodVector start good X)
          (star (preparationGoodVector start good X))).traceNorm / 2 ≤ 0.01) :
    ∃ (anc : ℕ) (Alg : PreparationAlgorithm I (Bool × Fin anc)),
      Alg.start = start ∧ Alg.goodData = good ∧ QueryCount (controlledPreparationCircuit Alg n) = n ∧
      SolvesControlledAmplification Alg n aStar := by
  obtain ⟨anc, Alg, hstart, hgood, hcount, hOutput⟩ :=
    observed_controlled_preparation_output P hP ψ hψ start good n
  refine ⟨anc, Alg, hstart, hgood, hcount, ?_⟩
  intro X hX
  rw [hstart, hgood]
  intro ha hp
  obtain ⟨hcap, herr⟩ := hAmplify X hX ha hp
  rw [hOutput X hX hcap]
  exact herr

end ObservedContracts

/-- The full nontrivial amplification promise range with genuine
controlled forward words and the same query budget. -/
theorem controlled_amplification_lower_bound_full_promise :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d anc : ℕ) (aStar : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin (2 * d)) (Bool × Fin anc)) (hd : 1 < d),
        0 < aStar → aStar ≤ 1 →
        Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
        Alg.goodData = (fun i => decide (i.val < d)) →
        SolvesControlledAmplification Alg n aStar →
        c * min ((2 * d : ℕ) : ℝ) (1 / aStar ^ 2) ≤ (n : ℝ) := by
  obtain ⟨c, hc, hForward⟩ := forward_amplification_lower_bound_full_promise
  refine ⟨c, hc, ?_⟩
  intro d anc aStar n Alg hd ha hOne hstart hgood hAmplify
  obtain ⟨compiled⟩ := finite_phase_forward_decontrol (Fin (2 * d)) (Fin anc) Alg n (n + 1) (by omega)
  exact hForward d compiled.anc aStar n compiled.forward hd ha hOne
    (compiled.start_eq.trans hstart) (compiled.good_eq.trans hgood)
      (decontrolled_solves_amplification compiled aStar hAmplify)

/-- **Theorem 1.4** of [TangWright2025] with finite adaptive measurement
and genuine controlled forward access over the full positive promise
range when at least two good basis states are available. The bound refers
to the actual reached-branch query budget on the original promise. -/
theorem observed_controlled_amplification_lower_bound_full_promise :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d anc : ℕ) (aStar : ℝ) (n : ℕ) (hd : 1 < d)
        (P : ObservedCircuit ((Fin (2 * d) × Bool) × Fin anc)) (hP : observedWellFormed P)
        (ψ : QState ((Fin (2 * d) × Bool) × Fin anc)) (hψ : Normalized ψ),
        0 < aStar → aStar ≤ 1 →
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
  obtain ⟨c, hc, hFixed⟩ := controlled_amplification_lower_bound_full_promise
  refine ⟨c, hc, ?_⟩
  intro d anc aStar n hd P hP ψ hψ ha hOne
  dsimp only
  intro hAmplify
  let start : Fin (2 * d) := ⟨0, by omega⟩
  let good : Fin (2 * d) → Bool := fun i => decide (i.val < d)
  obtain ⟨m, Alg, hstart, hgood, _, hSolve⟩ :=
    observed_controlled_amplification_contract P hP ψ hψ start good n aStar hAmplify
  exact hFixed d m aStar n Alg hd ha hOne hstart hgood hSolve

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
