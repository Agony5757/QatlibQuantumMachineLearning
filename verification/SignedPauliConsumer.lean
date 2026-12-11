module

import QatlibQuantumMachineLearning.Papers.InfoLearnHKP21.WorstCasePauliLowerBound
import QatlibQuantumMachineLearning.Concepts.PauliOverlap.Parseval

open Matrix
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21
open QatlibQuantumMachineLearning.Papers.InfoLearnHKP21
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open scoped BigOperators Classical ComplexOrder

example {n : ℕ} (A : Matrix (Reg n) (Reg n) ℂ) (hA : A.IsHermitian) :
    (∑ a : Fin n → Fin 4, (trace (pauliWord a * A)).re ^ 2) =
      (2 : ℝ) ^ n * (trace (A * A)).re :=
  QatlibQuantumMachineLearning.Papers.ExpLearnHuang21.sum_sq_pauli_overlaps A hA

example {n : ℕ} (A : Matrix (Reg n) (Reg n) ℂ) (hA : A.IsHermitian) :
    (∑ a : Fin n → Fin 4, (trace (pauliWord a * A)).re ^ 2) =
      (2 : ℝ) ^ n * (trace (A * A)).re :=
  QatlibQuantumMachineLearning.Concepts.PauliOverlap.sum_sq_pauli_overlaps A hA

example {n t : ℕ} {O : Type*} [Fintype O]
    (hn : 0 < n) (policy : ConventionalPauliPolicy n t O)
    (estimate : (Fin n → Fin 4) → (Fin t → O) → ℝ) (δ : ℝ)
    (herror : ∀ (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1),
      acceptanceProb (layerTreeLaw (policy.learningTree ρ hρ htr))
        (fun leaf => decide (∃ a, (1 : ℝ) / 4 ≤
          |estimate a leaf - (trace (pauliWord a * ρ)).re|)) ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ (t : ℝ) :=
  conventional_signed_pauli_sample_bound hn policy estimate δ herror
