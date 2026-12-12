module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.CalibratedPauliPrediction
import QatlibQuantumMachineLearning.Papers.ProcessShadow23.MeasuredSeedQueries

open QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- The explicit degree even applies to a unit mean-square error target. -/
example : (2/3 : ℝ)^(calibratedPauliDegree 1 + 1) ≤ (1/2 : ℝ) := by
  simpa only [one_pow] using calibrated_pauli_degree_tail_le 1 zero_lt_one

#check calibrated_pauli_batch_prediction
#check measured_seed_shadow_pauli_query_lower_bound
