module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.EmpiricalConcentration
import QatlibQuantumMachineLearning.Papers.ProcessShadow23.StabilizerFeatures

open MeasureTheory ProbabilityTheory QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- Distinct one-qubit Pauli features are orthogonal under all six actual
stabilizer training states. -/
example :
    (∑ choice : Fin 3 × Bool,
      inner ℝ (pauliObservable (localPauli 1))
        (singleQubitStabilizer choice.1 choice.2).M *
      inner ℝ (pauliObservable (localPauli 2))
        (singleQubitStabilizer choice.1 choice.2).M) / 6 = 0 := by
  simpa using single_qubit_stabilizer_moment 1 2

/-- The sample mean bound imports through the ordinary learning interface. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin 4 → Ω → ℝ) (hIndep : iIndepFun X μ)
    (hMeasurable : ∀ i, AEMeasurable (X i) μ)
    (hBounded : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) :
    μ.real {ω | 1 / 2 ≤ |(∑ i, X i ω) / 4 - (∑ i, ∫ x, X i x ∂μ) / 4|} ≤
      2 * Real.exp (-1 / 2) := by
  have h := empirical_mean_deviation_le μ X hIndep hMeasurable hBounded (1 / 2)
    (by norm_num)
  norm_num at h ⊢
  exact h
