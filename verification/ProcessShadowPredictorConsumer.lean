module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.HeisenbergCoefficientBound
import QatlibQuantumMachineLearning.Papers.ProcessShadow23.SparseTrainingCost
meta import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliTrainingResources

open QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- With no retained nonidentity positions, the count of learned Pauli
features is at most one. On a zero-qubit register the filter can keep the
identity estimate without attenuation. -/
example : Fintype.card {p : Fin 2 → Fin 4 // pauliWeight p ≤ 0} ≤ 1 := by
  simpa using card_low_degree_pauli_le 2 0

example : thresholdedPauliEstimate 0 (1/8) 1 (3/4) = 3/4 := by
  norm_num [thresholdedPauliEstimate]

/-- info: (7, 15) -/
#guard_msgs in
#eval let enumerated := enumeratePauliWords 2 1; (enumerated.1.length, enumerated.2)

/-- info: (1, 1) -/
#guard_msgs in
#eval let enumerated := enumeratePauliWords 0 3; (enumerated.1.length, enumerated.2)

/-- info: (1, 3) -/
#guard_msgs in
#eval let enumerated := enumeratePauliWords 2 0; (enumerated.1.length, enumerated.2)

/-- info: (4, 6) -/
#guard_msgs in
#eval let enumerated := enumeratePauliWords 1 7; (enumerated.1.length, enumerated.2)

example : (enumeratePauliWords 2 1).2 ≤ 36 := by
  simpa using enum_pauli_words_cost_le 2 1

#check learned_pauli_prediction_eq_enumerated
