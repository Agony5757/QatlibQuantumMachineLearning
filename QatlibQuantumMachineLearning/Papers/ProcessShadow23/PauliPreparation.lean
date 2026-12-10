module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.QueryModel
public import QatlibQuantumMachineLearning.Papers.ExpLearnHuang21.ConventionalPauliLearning
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! The physical Pauli alternatives and their response pattern in Eqs. (33)–(36). -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Matrix
open Qatlib.Foundations.PureStateMath (Reg PauliX PauliZ permMatrix)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_adjoint)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21
open scoped RealInnerProductSpace ComplexOrder

private theorem single_pauli_trace (a b : Fin 4) :
    (∑ x : Bool, ∑ y : Bool, pauliBool a x y * pauliBool b y x) =
      if a = b then (2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_two, Fintype.sum_bool, pauliBool, pauliYBool,
      PauliX, PauliZ, permMatrix, Matrix.one_apply, Complex.I_mul_I]

/-- Pauli words on n qubits are trace-orthogonal with normalization 2ⁿ. -/
theorem pauli_word_trace_mul {n : ℕ} (a b : Fin n → Fin 4) :
    (pauliWord a * pauliWord b).trace = if a = b then (2 : ℂ)^n else 0 := by
  let f (j : Fin n) (x y : Bool) := pauliBool (a j) x y * pauliBool (b j) y x
  calc
    _ = ∑ x : Reg n, ∏ j : Fin n, ∑ y : Bool, f j (x j) y := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliWord]
      apply Finset.sum_congr rfl
      intro x _
      change (∑ y : Reg n, (∏ j, pauliBool (a j) (x j) (y j)) *
        (∏ j, pauliBool (b j) (y j) (x j))) = _
      rw [Fintype.prod_sum]
      simp only [f, Finset.prod_mul_distrib]
    _ = ∏ j : Fin n, ∑ x : Bool, ∑ y : Bool, f j x y :=
      (Fintype.prod_sum (fun (j : Fin n) (x : Bool) => ∑ y : Bool, f j x y)).symm
    _ = _ := by
      simp only [f, single_pauli_trace]
      by_cases h : a = b
      · simp [h]
      · rw [ite_eq_right h]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- Bundle a positive trace-one operator as a physical state. -/
def stateOfMatrix {n : ℕ} (A : Matrix (Reg n) (Reg n) ℂ)
    (hA : A.PosSemidef) (hTrace : A.trace = 1) : MState (Reg n) where
  M := ⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr hA
  tr := by
    change A.trace.re = 1
    rw [hTrace, Complex.one_re]

/-- The maximally mixed output state used in Eq. (36). -/
noncomputable def depolarizingOutput (n : ℕ) : MState (Reg n) :=
  stateOfMatrix (pauliNullState n) pauliNullState_pos pauliNullState_trace

/-- The physical state (I + 3εQ)/2ⁿ in Eq. (33). -/
noncomputable def pauliPreparation {n : ℕ} (a : NonidentityPauli n) (ε : ℝ)
    (hε : 3*ε ∈ Set.Icc (-1 : ℝ) 1) : MState (Reg n) :=
  stateOfMatrix (pauliAlternativeState a (3*ε)) (pauliAlternativeState_pos _ _ hε)
    (pauliAlternativeState_trace _ _)

/-- A Hermitian observable formed from a Pauli word. -/
noncomputable def pauliObservable {n : ℕ} (a : Fin n → Fin 4) : HermitianMat (Reg n) ℂ :=
  ⟨pauliWord a, Matrix.isHermitian_iff_isSelfAdjoint.mp (word_adjoint a)⟩

/-- For every physical input, each nonidentity Pauli has zero expectation
after applying the maximally depolarizing channel of Eq. (36). -/
theorem depolarizing_pauli_expectation {n : ℕ} (a : NonidentityPauli n) (input : MState (Reg n)) :
    inner ℝ (pauliObservable a.val) ((CPTPMap.replacement (depolarizingOutput n)) input).M = 0 := by
  rw [CPTPMap.replacement_apply, HermitianMat.inner_eq_re_trace]
  change (Matrix.trace (pauliWord a.val * pauliNullState n)).re = 0
  exact pauliNull_expectation a

/-- For every physical input, the Pauli preparation channel in Eq. (34)
has expectation 3ε in the selected direction and zero in every other
nonidentity Pauli direction, as in Eq. (35). -/
theorem pauli_preparation_expectation {n : ℕ} (a b : NonidentityPauli n) (ε : ℝ)
    (hε : 3*ε ∈ Set.Icc (-1 : ℝ) 1) (input : MState (Reg n)) :
    inner ℝ (pauliObservable a.val) ((CPTPMap.replacement (pauliPreparation b ε hε)) input).M =
      if a = b then 3*ε else 0 := by
  rw [CPTPMap.replacement_apply, HermitianMat.inner_eq_re_trace]
  change (Matrix.trace (pauliWord a.val * pauliAlternativeState b (3*ε))).re = _
  by_cases hab : a = b
  · subst b
    simpa using pauliAlternative_expectation a (3*ε)
  · have hn : a.val ≠ b.val := fun eq => hab (Subtype.ext eq)
    have hTr : (pauliWord a.val).trace = 0 := by
      simpa only [pauliWord_identity, Matrix.mul_one, ite_eq_right a.property] using
        pauli_word_trace_mul a.val (identityPauliLabel n)
    simp [hab, pauliAlternativeState, Matrix.mul_add,
      Matrix.trace_smul, Matrix.trace_add, hTr, pauli_word_trace_mul, hn]

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
