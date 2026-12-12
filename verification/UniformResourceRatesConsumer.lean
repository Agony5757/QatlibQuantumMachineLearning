module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.UniformResourceRates

open QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- A single locality constant gives a query upper bound for arbitrary
batch sizes and confidence levels in the small-error regime. -/
example (κ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) (ε δ : ℝ),
    2 ≤ n → 0 < M → 0 < ε → ε ≤ 1/2 → 0 < δ → δ ≤ 1 →
    let k := calibratedPauliDegree ε
    let accuracy := calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε
    M * stabilizerQuerySamples n k M accuracy δ ≤
      M * max 1 ⌈256 * Real.log (2 * (n : ℝ) * M / δ) *
        Real.exp (C * Real.log (n : ℝ) * Real.log (1/ε))⌉₊ := by
  obtain ⟨C, hC, rates⟩ := calibrated_local_uniform_resource_rates κ
  exact ⟨C, hC, fun n M ε δ hn hM hε hεmax hδ hδmax =>
    (rates n M ε δ hn hM hε hεmax hδ hδmax).1⟩
