module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.SparseTrainingCost

open QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- In the degree-zero case, the training bound per query reduces to
the accumulation and filtering constant. -/
example (n M N : ℕ) (hN : 0 < N) : sparsePauliTrainingOps n 0 M N ≤ M * N * 9 := by
  simpa using sparse_pauli_training_ops_le n 0 M N hN

#check learned_pauli_coefficient_eq_sparse
#check learned_pauli_prediction_eq_low_sum
