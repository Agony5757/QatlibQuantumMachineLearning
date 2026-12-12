module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.SparsePauliRepresentation
meta import QatlibQuantumMachineLearning.Papers.ProcessShadow23.SparsePauliRepresentation

open QatlibQuantumMachineLearning.Papers.ProcessShadow23

-- Concrete executable check of compact sparse low-weight Pauli enumeration
-- on 3 qubits up to weight 1: 1 + 3 * 3 = 10 canonical words.
/-- info: 10 -/
#guard_msgs in
#eval (enumerateSparsePauliWords 3 1).1.length

-- Concrete executable check of counted sparse Pauli word comparison.
/-- info: (true, 3) -/
#guard_msgs in
#eval compareSparsePauliWord (n := 4) [(0, 0), (2, 2)] [(0, 0), (2, 2)]

/-- info: (false, 2) -/
#guard_msgs in
#eval compareSparsePauliWord (n := 4) [(0, 0), (2, 2)] [(0, 0), (3, 1)]

-- Ordinary consumer check: canonical sparse word weight, sparse comparison,
-- sparse enumeration bijection, sparse stabilizer feature evaluation,
-- counted local coefficient expansion, grouping, and qubit-degree counting.
example (sample : StabilizerDraw 4) :
    let w : SparsePauliWord 4 := [(0, 0), (2, 2)]
    pauliWeight (sparseWordToDense w) = 2 ∧
      (evalSparseStabilizerFeature w sample).1 = stabilizerWordFeature (sparseWordToDense w) sample ∧
      (evalSparseStabilizerFeature w sample).2 = 7 := by
  have hCan : IsCanonicalSparseWord ([(0, 0), (2, 2)] : SparsePauliWord 4) := by
    simp [IsCanonicalSparseWord]
  obtain ⟨hVal, hCost⟩ := eval_sparse_stabilizer_feature_spec hCan sample
  exact ⟨pauli_weight_sparse_word hCan, hVal, hCost⟩

example (n k : ℕ) :
    (enumerateSparsePauliWords n k).1.length =
      Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} ∧
    (enumerateSparsePauliWords n k).2 ≤ 3 * (n + 1) * ((k + 1) * (3 * max n 1) ^ k) :=
  let h := enumerate_sparse_pauli_words_spec n k
  ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

example {n c : ℕ} {I : Type*} [DecidableEq I] (terms : Finset I)
    (sites : I → Finset (Fin n))
    (hNe : ∀ i ∈ terms, (sites i).Nonempty)
    (hDeg : ∀ q : Fin n, (terms.filter fun i => q ∈ sites i).card ≤ c) :
    terms.card ≤ c * n :=
  few_body_nonempty_term_count_le_of_qubit_degree terms sites hNe hDeg

example {m : ℕ} (A : HermitianMat (Qatlib.Foundations.PureStateMath.Reg m) ℂ)
    (p : Fin m → Fin 4) :
    (countedLocalPauliCoeff A p).1 = localPauliCoefficient A p ∧
      (countedLocalPauliCoeff A p).2 ≤ 2 ^ m * (2 * m + 8) + m + 1 :=
  counted_local_pauli_coeff_spec A p

open scoped Classical in
example {n κ : ℕ} {I : Type*} [DecidableEq I]
    (terms : Finset I) (sites : I → Finset (Fin n))
    (A : ∀ i, HermitianMat (Qatlib.Foundations.PureStateMath.Reg (sites i).card) ℂ)
    (hSites : ∀ i ∈ terms, (sites i).card ≤ κ) :
    (countedFewBodyPauliOneNorm terms.toList sites A).1 =
      observablePauliOneNorm (∑ i ∈ terms, embedFewBody (sites i) (A i)) :=
  (counted_few_body_pauli_one_norm_spec terms sites A hSites).1
