module

import QatlibQuantumMachineLearning.Papers.InformationBounds21.WorstCasePauliLowerBound

open Matrix
open QatlibQuantumMachineLearning.Papers.LearningExperiments21
open QatlibQuantumMachineLearning.Papers.InformationBounds21
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open scoped Classical ComplexOrder

example {n t : ℕ} {O : Type*} [Fintype O]
    (hn : 0 < n) (policy : ConventionalPauliPolicy n t O)
    (estimate : (Fin n → Fin 4) → (Fin t → O) → ℝ) (δ : ℝ)
    (herror : ∀ (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1),
      acceptanceProb (layerTreeLaw (policy.learningTree ρ hρ htr))
        (fun leaf => decide (∃ a, (1 : ℝ) / 4 ≤
          |estimate a leaf - (trace (pauliWord a * ρ)).re|)) ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ (t : ℝ) :=
  conventional_signed_pauli_sample_bound hn policy estimate δ herror
