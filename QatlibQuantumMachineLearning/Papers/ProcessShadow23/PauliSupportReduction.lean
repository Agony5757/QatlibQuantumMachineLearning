module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliPredictionError

/-! Reduction of Pauli feature energy to the sites on which it is supported. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool)
open scoped Kronecker RealInnerProductSpace

variable {n : ℕ}

/-- The canonical finite indexing of a selected set of register sites. -/
noncomputable def supportIndex (sites : Finset (Fin n)) : sites ≃ Fin sites.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe sites)

/-- Split a register into the selected sites and their complement. -/
noncomputable def splitPauliSupport (sites : Finset (Fin n)) :
    Reg n ≃ Reg sites.card × ({i : Fin n // i ∉ sites} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ sites) (fun _ => Bool)).trans
    (((supportIndex sites).arrowCongr (Equiv.refl Bool)).prodCongr (Equiv.refl _))

/-- Extend a word on the support by identities on all other sites. -/
noncomputable def extendPauliSupport (sites : Finset (Fin n))
    (p : Fin sites.card → Fin 4) (i : Fin n) : Fin 4 :=
  if hi : i ∈ sites then p (supportIndex sites ⟨i, hi⟩) else 0

/-- The reduced physical state on the selected qubits, indexed as a register
of the size of the support. -/
noncomputable def reducePauliSupport (sites : Finset (Fin n)) (ρ : MState (Reg n)) :
    MState (Reg sites.card) :=
  (ρ.relabel (splitPauliSupport sites).symm).traceRight

private theorem trace_kron_identity_mul {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (P : Matrix I I ℂ) (A : Matrix (I × J) (I × J) ℂ) :
    ((P ⊗ₖ (1 : Matrix J J ℂ)) * A).trace = (P * A.traceRight).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.traceRight, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- After splitting the register, extending a Pauli word by identities
is its tensor product with the identity on the complementary sites. -/
theorem extend_pauli_support_entries (sites : Finset (Fin n))
    (p : Fin sites.card → Fin 4) (x y : Reg n) :
    pauliWord (extendPauliSupport sites p) x y =
      (pauliWord p ⊗ₖ (1 : Matrix ({i : Fin n // i ∉ sites} → Bool)
        ({i : Fin n // i ∉ sites} → Bool) ℂ))
        (splitPauliSupport sites x) (splitPauliSupport sites y) := by
  simp only [pauliWord, Matrix.kroneckerMap_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ sites)]
  congr 1
  · let : Fintype {i : Fin n // i ∈ sites} := Subtype.fintype (fun i : Fin n => i ∈ sites)
    apply Fintype.prod_equiv (supportIndex sites)
    intro i
    change pauliBool (extendPauliSupport sites p i) (x i) (y i) =
      pauliBool (p (supportIndex sites i))
        (x ((supportIndex sites).symm (supportIndex sites i)))
        (y ((supportIndex sites).symm (supportIndex sites i)))
    rw [Equiv.symm_apply_apply]
    simp only [extendPauliSupport, dite_eq_left i.property]
  · have hLocal (i : {i : Fin n // i ∉ sites}) :
        pauliBool (extendPauliSupport sites p i) (x i) (y i) =
          if x i = y i then 1 else 0 := by
      simp [extendPauliSupport, i.property, pauliBool, Matrix.one_apply]
    simp_rw [hLocal]
    simp only [splitPauliSupport, Equiv.trans_apply, Equiv.prodCongr_apply,
      Matrix.one_apply]
    split_ifs with h
    · apply Finset.prod_eq_one
      intro i _
      exact ite_eq_left (congrFun h i)
    · have hx : ∃ i : {i : Fin n // i ∉ sites}, x i ≠ y i := by
        by_contra! hEq
        exact h (funext hEq)
      obtain ⟨i, hi⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- A Pauli feature supported inside the chosen sites can be evaluated
after tracing out the complement. -/
theorem pauli_feature_reduce_support (sites : Finset (Fin n)) (ρ : MState (Reg n))
    (p : Fin sites.card → Fin 4) :
    pauliStateFeature (extendPauliSupport sites p) ρ =
      pauliStateFeature p (reducePauliSupport sites ρ) := by
  let e := splitPauliSupport sites
  let A := ρ.m.submatrix e.symm e.symm
  let P := (pauliWord p ⊗ₖ (1 : Matrix ({i : Fin n // i ∉ sites} → Bool)
    ({i : Fin n // i ∉ sites} → Bool) ℂ))
  have hReindex : (pauliWord (extendPauliSupport sites p) * ρ.m).trace = (P * A).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply Fintype.sum_equiv e
    intro x
    apply Fintype.sum_equiv e
    intro y
    rw [extend_pauli_support_entries]
    simp [A, e, P]
  simp only [pauliStateFeature, HermitianMat.inner_eq_re_trace]
  change (pauliWord (extendPauliSupport sites p) * ρ.m).trace.re =
    (pauliWord p * A.traceRight).trace.re
  rw [hReindex, trace_kron_identity_mul]

/-- Restricted Pauli features obey the purity energy bound in the number
of retained qubits, including the case of empty support. -/
theorem sum_pauli_features_on_support_le (sites : Finset (Fin n)) (ρ : MState (Reg n)) :
    (∑ p : Fin sites.card → Fin 4, (pauliStateFeature (extendPauliSupport sites p) ρ)^2) ≤
      (2 : ℝ)^sites.card := by
  simp_rw [pauli_feature_reduce_support]
  exact sum_pauli_feature_squares_le (reducePauliSupport sites ρ)

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
