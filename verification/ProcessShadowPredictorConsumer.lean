import QatlibQuantumMachineLearning.Papers.ProcessShadow23.HeisenbergCoefficientBound

open QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- With no retained nonidentity positions, the count of learned Pauli
features is at most one. On a zero-qubit register the filter can keep the
identity estimate without attenuation. -/
example : Fintype.card {p : Fin 2 → Fin 4 // pauliWeight p ≤ 0} ≤ 1 := by
  simpa using card_low_degree_pauli_le 2 0

example : thresholdedPauliEstimate 0 (1/8) 1 (3/4) = 3/4 := by
  norm_num [thresholdedPauliEstimate]
