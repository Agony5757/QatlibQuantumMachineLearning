module

import QatlibQuantumMachineLearning.Papers.NeuralQK25.NeuralQuantumKernel

/-! Ordinary consumer for `NeuralQK25` (`arXiv:2401.04642v2`). -/

namespace NeuralQK25Consumer

open scoped Matrix
open QatlibQuantumMachineLearning.Papers.NeuralQK25

example : qnnParamCount 4 7 = 147 := by
  have h := qnn_iterative_scaling_and_purity.1 4 7 (by decide)
  simpa using h

example (V O ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (O * (V * ρ * Vᴴ)) = Matrix.trace ((Vᴴ * O * V) * ρ) :=
  last_layer_split_representer_and_eq12_audit.1 V O ρ

example : Matrix.trace (pauliZ * (ryQuarter * plusDensity * ryQuarterᴴ)) = (-1 : ℂ) ∧
    Matrix.trace ((ryQuarter * pauliZ * ryQuarterᴴ) * plusDensity) = (1 : ℂ) :=
  ⟨last_layer_split_representer_and_eq12_audit.2.1.2.1,
   last_layer_split_representer_and_eq12_audit.2.1.2.2.1⟩

example (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (ampDampK0 γ)ᴴ * ampDampK0 γ + (ampDampK1 γ)ᴴ * ampDampK1 γ = 1 :=
  neural_kernels_psd_alignment_and_noise.2.2.2.2.2.1 γ h0 h1

example (k lam1 lam2 : ℝ) (hk : 0 ≤ k) (h1 : 0 < lam1) (hle : lam1 ≤ lam2) :
    k / (k + lam2) ^ 2 ≤ k / (k + lam1) ^ 2 :=
  (perfect_training_redundancy_and_capacity.2.2.2 k lam1 lam2 hk h1 hle).2

end NeuralQK25Consumer
