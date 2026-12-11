import QatlibQuantumMachineLearning.Papers.ProcessShadow23.FewBodyObservables

open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.ProcessShadow23

/-- Any one-qubit Hermitian observable, acting on any selected qubit
of a larger register, has global Pauli degree at most one. -/
example {n : ℕ} (i : Fin n) (A : HermitianMat (Reg ({i} : Finset (Fin n)).card) ℂ) :
    embedFewBody ({i} : Finset (Fin n)) A ∈ pauliDegreeSubspace n 1 := by
  exact embedded_few_body_in_degree {i} A (by simp)

#check calibrated_few_body_pauli_batch_prediction
