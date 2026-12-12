module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.LocalObservableBudget

open QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- A single Pauli term with at most κ active sites can be consumed by
the local predictor's uniform calibration. -/
example {n κ : ℕ} (p : Fin n → Fin 4) (hp : pauliWeight p ≤ κ) :
    pauliObservable p ∈ pauliDegreeSubspace n κ := by
  simpa using sum_pauli_smul_mem_degree (n := n) (κ := κ)
    ({()} : Finset Unit) (fun _ => p) (fun _ => 1) (fun _ _ => hp)

#check calibrated_local_pauli_batch_prediction
#check calibrated_local_query_count_le_pow
