module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.MeasuredPrediction

open MeasureTheory QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- A constant hypothesis has the same risk and averaged error under every
input probability measure, including a measure with infinite support. -/
example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ε : ℝ) (hε : 0 ≤ ε) (reported expected : ℝ) (hRisk : (reported - expected) ^ 2 ≤ ε ^ 2) :
    |(∫ _ : X, reported ∂μ) - expected| ≤ ε := by
  apply abs_integral_sub_le_of_mean_square μ (fun _ => reported) expected hε
  · exact integrable_const _
  · exact integrable_const _
  · simpa [integral_const, Measure.real, measure_univ] using hRisk
