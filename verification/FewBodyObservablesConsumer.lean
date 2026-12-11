import QatlibQuantumMachineLearning.Papers.ProcessShadow23.SparseThresholdScale

open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- Any one-qubit Hermitian observable, acting on any selected qubit
of a larger register, has global Pauli degree at most one. -/
example {n : ℕ} (i : Fin n) (A : HermitianMat (Reg ({i} : Finset (Fin n)).card) ℂ) :
    embedFewBody ({i} : Finset (Fin n)) A ∈ pauliDegreeSubspace n 1 := by
  exact embedded_few_body_in_degree {i} A (by simp)

#check calibrated_few_body_pauli_batch_prediction
#check few_body_threshold_scale_eq_grouped

/-- Contributions to the same Pauli word cancel before taking the
absolute value in the threshold scale. -/
example {n : ℕ} (p : Fin n → Fin 4) (a : ℝ) :
    observablePauliOneNorm (∑ i : Bool, (if i then a else -a) • pauliObservable p) = 0 := by
  rw [observable_pauli_one_norm_eq_sparse Finset.univ (fun _ : Bool => p)]
  apply Finset.sum_eq_zero
  intro q _
  by_cases h : q = p <;> simp [h]
