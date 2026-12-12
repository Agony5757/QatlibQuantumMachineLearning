module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PaperQueryScaling

open QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- An identity-only observable uses the κ = 0 inverse-tolerance
bound with the degree chosen by the squared-error budget. -/
example (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let k := calibratedPauliDegree ε
    1 / (calibratedPauliAccuracy n k (pauliFeatureCap n 0) ε / 2)^2 ≤
      128 * (6 * (max n 1 : ℕ) : ℝ)^(6*k+1) := by
  simpa only [mul_zero, add_zero] using calibrated_local_inverse_tolerance_sq_source_pow n 0 ε hε

#check calibrated_local_query_count_source_log
#check calibrated_local_training_count_source_log
