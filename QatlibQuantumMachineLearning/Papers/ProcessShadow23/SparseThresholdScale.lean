module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.FewBodyObservables

/-! Exact sparse evaluation of Algorithm 1's observable scale. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open scoped RealInnerProductSpace

/-- Given any sparse Pauli representation, merge duplicate words before
taking absolute values. This computes the exact threshold scale in
Algorithm 1 from the input terms, including cancellations. -/
theorem observable_pauli_one_norm_eq_sparse {n : ℕ} {I : Type*}
    (terms : Finset I) (w : I → Fin n → Fin 4) (c : I → ℝ) :
    observablePauliOneNorm (∑ i ∈ terms, c i • pauliObservable (w i)) =
      ∑ p ∈ terms.image w, |∑ i ∈ terms, if p = w i then c i else 0| := by
  have hCoeff (p : Fin n → Fin 4) :
      (1/2 : ℝ)^n * inner ℝ (pauliObservable p) (∑ i ∈ terms, c i • pauliObservable (w i)) =
        ∑ i ∈ terms, if p = w i then c i else 0 := by
    rw [inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_right, HermitianMat.inner_eq_re_trace]
    change (1/2 : ℝ)^n * (c i * (pauliWord p * pauliWord (w i)).trace.re) = _
    rw [pauli_word_trace_mul]
    by_cases h : p = w i
    · have hscale : (1/2 : ℝ)^n * (2:ℝ)^n = 1 := by
        rw [← mul_pow]
        norm_num
      simp only [h, ite_true, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_pow, Complex.ofReal_re]
      calc
        _ = c i * ((1/2 : ℝ)^n * (2:ℝ)^n) := by ring
        _ = _ := by rw [hscale, mul_one]
    · simp [h]
  unfold observablePauliOneNorm
  simp_rw [hCoeff]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hAbsent
  rw [Finset.sum_eq_zero, abs_zero]
  intro i hi
  exact ite_eq_right (fun h => hAbsent (Finset.mem_image.mpr ⟨i, hi, h.symm⟩))

/-- For the local-matrix inputs, the exact threshold scale uses the
grouped local Pauli expansions. The number of local entries before
grouping is bounded by the input term count times four to the locality. -/
theorem few_body_threshold_scale_eq_grouped {n κ : ℕ} {I : Type*}
    (terms : Finset I) (sites : I → Finset (Fin n))
    (A : ∀ i, HermitianMat (Reg (sites i).card) ℂ)
    (hSites : ∀ i ∈ terms, (sites i).card ≤ κ) :
    let entries := terms.sigma (fun i => (Finset.univ : Finset (Fin (sites i).card → Fin 4)))
    let w := fun row : (Σ i : I, Fin (sites i).card → Fin 4) => extendPauliSupport (sites row.1) row.2
    let c := fun row : (Σ i : I, Fin (sites i).card → Fin 4) => localPauliCoefficient (A row.1) row.2
    observablePauliOneNorm (∑ i ∈ terms, embedFewBody (sites i) (A i)) =
      (∑ p ∈ entries.image w, |∑ row ∈ entries, if p = w row then c row else 0|) ∧
      entries.card ≤ terms.card * 4^κ := by
  intro entries w c
  have hExpanded : (∑ i ∈ terms, embedFewBody (sites i) (A i)) =
      ∑ row ∈ entries, c row • pauliObservable (w row) := by
    rw [show entries = terms.sigma _ from rfl, Finset.sum_sigma]
    exact Finset.sum_congr rfl (fun i _ => embedded_few_body_pauli_expansion (sites i) (A i))
  refine ⟨hExpanded ▸ observable_pauli_one_norm_eq_sparse entries w c, ?_⟩
  change (terms.sigma (fun i => (Finset.univ : Finset (Fin (sites i).card → Fin 4)))).card ≤ _
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _i ∈ terms, 4^κ := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (hSites i hi)
    _ = _ := by simp

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
