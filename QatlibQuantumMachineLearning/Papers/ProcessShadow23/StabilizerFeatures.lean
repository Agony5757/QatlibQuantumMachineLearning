module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliPreparation

/-! The six single-qubit states used in the stabilizer training ensemble. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21
open scoped RealInnerProductSpace

/-- A one-qubit Pauli label represented as a length-one word. -/
def localPauli (p : Fin 4) : Fin 1 → Fin 4 := fun _ => p

/-- Turn a nonzero one-qubit label into a nonidentity Pauli word. -/
def nonidentityLocalPauli (p : Fin 4) (hp : p ≠ 0) : NonidentityPauli 1 :=
  ⟨localPauli p, fun eq => hp (congrFun eq 0)⟩

/-- The eigenvalue selected by the sign bit in a single-qubit stabilizer sample. -/
def stabilizerSign (positive : Bool) : ℝ := if positive then 1 else -1

/-- The normalized Pauli eigenstate for one of the three axes and one of
the two eigenvalues. Uniform sampling of these six choices is the local
training distribution of Algorithm 1. -/
noncomputable def singleQubitStabilizer (axis : Fin 3) (positive : Bool) : MState (Reg 1) :=
  pauliPreparation (nonidentityLocalPauli axis.succ (Fin.succ_ne_zero _))
    (stabilizerSign positive / 3) (by
      cases positive <;> norm_num [stabilizerSign, Set.mem_Icc])

/-- In a local stabilizer state, the identity has feature one, the
chosen axis has the selected sign, and the transverse axes have zero. -/
theorem single_qubit_stabilizer_feature (p : Fin 4) (axis : Fin 3) (positive : Bool) :
    inner ℝ (pauliObservable (localPauli p)) (singleQubitStabilizer axis positive).M =
      if p = 0 then 1 else if p = axis.succ then stabilizerSign positive else 0 := by
  by_cases hp : p = 0
  · subst p
    have hId : pauliObservable (localPauli (0 : Fin 4)) = (1 : HermitianMat (Reg 1) ℂ) := by
      ext i j
      change pauliWord (identityPauliLabel 1) i j = (1 : Matrix (Reg 1) (Reg 1) ℂ) i j
      rw [pauliWord_identity]
    rw [hId, HermitianMat.one_inner, MState.tr, ite_eq_left (rfl : (0 : Fin 4) = 0)]
  · let a := nonidentityLocalPauli p hp
    let b := nonidentityLocalPauli axis.succ (Fin.succ_ne_zero _)
    let amplitude := stabilizerSign positive / 3
    have hAmplitude : 3 * amplitude ∈ Set.Icc (-1 : ℝ) 1 := by
      cases positive <;> norm_num [amplitude, stabilizerSign, Set.mem_Icc]
    have hEq : a = b ↔ p = axis.succ := by
      constructor
      · intro h
        exact congrArg (fun x : NonidentityPauli 1 => x.val 0) h
      · intro h
        apply Subtype.ext
        simp [a, b, nonidentityLocalPauli, h]
    have h := pauli_preparation_expectation a b amplitude hAmplitude (depolarizingOutput 1)
    rw [CPTPMap.replacement_apply] at h
    simp only [hEq] at h
    rw [ite_eq_right hp]
    change inner ℝ (pauliObservable a.val) (pauliPreparation b amplitude hAmplitude).M = _
    rw [h]
    have hSign : 3 * amplitude = stabilizerSign positive := by unfold amplitude; ring
    rw [hSign]

/-- The covariance of the four local Pauli features under the six equiprobable
stabilizer states is diagonal, with diagonal entries one and one third. -/
theorem single_qubit_stabilizer_moment (p q : Fin 4) :
    (∑ choice : Fin 3 × Bool,
      inner ℝ (pauliObservable (localPauli p))
        (singleQubitStabilizer choice.1 choice.2).M *
      inner ℝ (pauliObservable (localPauli q))
        (singleQubitStabilizer choice.1 choice.2).M) / 6 =
      if p = q then (if p = 0 then 1 else (1 : ℝ) / 3) else 0 := by
  simp_rw [single_qubit_stabilizer_feature]
  rw [Fintype.sum_prod_type]
  fin_cases p <;> fin_cases q <;>
    norm_num [Fin.sum_univ_three, Fintype.sum_bool, stabilizerSign, Fin.succ]

/-- A Pauli word feature on independent local draws, expressed as the product
of the one-qubit Born features. -/
noncomputable def stabilizerWordFeature {n : ℕ} (p : Fin n → Fin 4)
    (sample : Fin n → Fin 3 × Bool) : ℝ :=
  ∏ i, inner ℝ (pauliObservable (localPauli (p i)))
    (singleQubitStabilizer (sample i).1 (sample i).2).M

/-- The covariance of the product features is diagonal. The diagonal factor
is one third for every nonidentity position of the Pauli word. -/
theorem product_stabilizer_feature_moment {n : ℕ} (p q : Fin n → Fin 4) :
    (∑ sample, stabilizerWordFeature p sample * stabilizerWordFeature q sample) /
      (6 : ℝ)^n =
    if p = q then (1 / 3 : ℝ) ^ (Finset.univ.filter fun i => p i ≠ 0).card else 0 := by
  let localProduct (i : Fin n) (choice : Fin 3 × Bool) :=
    inner ℝ (pauliObservable (localPauli (p i))) (singleQubitStabilizer choice.1 choice.2).M *
    inner ℝ (pauliObservable (localPauli (q i))) (singleQubitStabilizer choice.1 choice.2).M
  calc
    _ = (∑ sample : Fin n → Fin 3 × Bool, ∏ i, localProduct i (sample i)) / (6 : ℝ)^n := by
      simp only [stabilizerWordFeature, ← Finset.prod_mul_distrib, localProduct]
    _ = (∏ i, (∑ choice, localProduct i choice) / 6) := by
      rw [← Fintype.prod_sum, Finset.prod_div_distrib]
      simp
    _ = ∏ i, if p i = q i then (if p i = 0 then 1 else (1 : ℝ) / 3) else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      exact single_qubit_stabilizer_moment (p i) (q i)
    _ = _ := by
      by_cases hpq : p = q
      · subst q
        rw [ite_eq_left rfl]
        simp only [↓reduceIte]
        let t := Finset.univ.filter fun i => p i ≠ 0
        change _ = (1 / 3 : ℝ) ^ t.card
        calc
          _ = ∏ i ∈ t, (if p i = 0 then 1 else (1 : ℝ) / 3) := by
            symm
            apply Finset.prod_subset (Finset.filter_subset _ _)
            intro i _ hi
            have hzero : p i = 0 := by simpa [t] using hi
            simp [hzero]
          _ = _ := by
            rw [← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have hne := (Finset.mem_filter.mp hi).2
            exact ite_eq_right hne
      · rw [ite_eq_right hpq]
        have hi : ∃ i, p i ≠ q i := by
          by_contra! h
          exact hpq (funext h)
        obtain ⟨i, hi⟩ := hi
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- A uniform average against a Pauli feature extracts its coefficient
from a Pauli expansion, with the attenuation of Eq. (45). The expansion
is given as a linear combination of all product-state features. -/
theorem product_stabilizer_recovers_coefficient {n : ℕ}
    (coefficient : (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4) :
    (∑ sample, stabilizerWordFeature p sample *
      (∑ q, coefficient q * stabilizerWordFeature q sample)) / (6 : ℝ)^n =
    coefficient p * (1 / 3 : ℝ) ^ (Finset.univ.filter fun i => p i ≠ 0).card := by
  calc
    _ = ∑ q, coefficient q *
        ((∑ sample, stabilizerWordFeature p sample * stabilizerWordFeature q sample) /
          (6 : ℝ)^n) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q _
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro sample _
      ring
    _ = _ := by
      simp only [product_stabilizer_feature_moment]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        simp [Ne.symm hqp]
      · simp

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
