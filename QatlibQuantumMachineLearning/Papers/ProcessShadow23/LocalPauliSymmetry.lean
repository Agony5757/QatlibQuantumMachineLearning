module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.StabilizerTrainingState
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Pauli-word signs induced by conjugating at a single site. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_adjoint word_unitary)
open MeasureTheory
open scoped RealInnerProductSpace

/-- The Pauli word obtained by placing one action at the selected site. -/
def singleSitePauli {n : ℕ} (site : Fin n) (label : Fin 4) : Fin n → Fin 4 :=
  fun i => if i = site then label else 0

/-- A single-qubit Pauli axis negates the other two nonidentity axes under
conjugation and fixes the identity and itself. -/
def pauliConjugationSign (axis label : Fin 4) : ℂ :=
  if axis = 0 ∨ label = 0 ∨ axis = label then 1 else -1

private theorem pauli_bool_conjugate (a p : Fin 4) :
    pauliBool a * pauliBool p * pauliBool a = pauliConjugationSign a p • pauliBool p := by
  ext x y
  fin_cases a <;> fin_cases p <;> cases x <;> cases y <;>
    norm_num [pauliConjugationSign, pauliBool, pauliYBool, Matrix.mul_apply, Fintype.sum_bool,
      Qatlib.Foundations.PureStateMath.PauliX, Qatlib.Foundations.PureStateMath.PauliZ,
      Qatlib.Foundations.PureStateMath.permMatrix, Complex.I_mul_I]

/-- A product of three tensor matrices has entries given by the product
of the respective local three-factor entries. -/
theorem tensor_product_matrices_triple_apply {n : ℕ} (a p b : Fin n → Matrix Bool Bool ℂ)
    (x y : Reg n) :
    ((Matrix.of (fun u v : Reg n => ∏ i, a i (u i) (v i))) *
     (Matrix.of (fun u v : Reg n => ∏ i, p i (u i) (v i))) *
     (Matrix.of (fun u v : Reg n => ∏ i, b i (u i) (v i)))) x y =
      ∏ i, (a i * p i * b i) (x i) (y i) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  simp_rw [Fintype.prod_sum, ← Finset.prod_mul_distrib]

/-- Conjugating a whole Pauli word by one local Pauli multiplies it by the
sign determined by the label at that site. -/
theorem pauli_word_conjugate_single_site {n : ℕ} (site : Fin n) (axis : Fin 4)
    (p : Fin n → Fin 4) :
    pauliWord (singleSitePauli site axis) * pauliWord p * pauliWord (singleSitePauli site axis) =
      pauliConjugationSign axis (p site) • pauliWord p := by
  ext x y
  rw [show (pauliWord (singleSitePauli site axis) * pauliWord p *
      pauliWord (singleSitePauli site axis)) x y = ∏ i,
      (pauliBool (singleSitePauli site axis i) * pauliBool (p i) *
        pauliBool (singleSitePauli site axis i)) (x i) (y i) from
    tensor_product_matrices_triple_apply _ _ _ x y]
  simp_rw [pauli_bool_conjugate, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  have hProduct :
      (∏ i, pauliConjugationSign (singleSitePauli site axis i) (p i)) =
        pauliConjugationSign axis (p site) := by
    rw [Finset.prod_eq_single site]
    · simp [singleSitePauli]
    · intro i _ hi
      simp [singleSitePauli, pauliConjugationSign, hi]
    · simp
  rw [hProduct]
  rfl

/-- For distinct local labels, there is a Pauli conjugation whose signs on
them have product minus one. -/
theorem exists_pauli_conjugation_separating {p q : Fin 4} (hne : p ≠ q) :
    ∃ axis : Fin 4, pauliConjugationSign axis p * pauliConjugationSign axis q = -1 := by
  have hFinite : ∀ p q : Fin 4, p ≠ q → ∃ a : Fin 4,
      ((a = 0 ∨ p = 0 ∨ a = p) ∧ ¬(a = 0 ∨ q = 0 ∨ a = q)) ∨
      (¬(a = 0 ∨ p = 0 ∨ a = p) ∧ (a = 0 ∨ q = 0 ∨ a = q)) := by decide
  obtain ⟨axis, h | h⟩ := hFinite p q hne
  · exact ⟨axis, by simp [pauliConjugationSign, h.1, h.2]⟩
  · exact ⟨axis, by simp [pauliConjugationSign, h.1, h.2]⟩

/-- The one-site Pauli acting as a unitary on the register. -/
noncomputable def singleSitePauliUnitary {n : ℕ} (site : Fin n) (axis : Fin 4) :
    Matrix.unitaryGroup (Reg n) ℂ :=
  ⟨pauliWord (singleSitePauli site axis), word_unitary _⟩

/-- The real Born feature of one Pauli word on a mixed state. -/
noncomputable def pauliStateFeature {n : ℕ} (p : Fin n → Fin 4) (ρ : MState (Reg n)) : ℝ :=
  inner ℝ (pauliObservable p) ρ.M

private theorem pauli_conjugation_sign_im (a p : Fin 4) : (pauliConjugationSign a p).im = 0 := by
  unfold pauliConjugationSign
  split <;> simp

/-- Conjugation of the state by a local Pauli transforms its word feature
by the same sign as conjugation of the measured observable. -/
theorem pauli_state_feature_local_conjugation {n : ℕ} (site : Fin n) (axis : Fin 4)
    (p : Fin n → Fin 4) (ρ : MState (Reg n)) :
    pauliStateFeature p (ρ.uConj (singleSitePauliUnitary site axis)) =
      (pauliConjugationSign axis (p site)).re * pauliStateFeature p ρ := by
  let U := pauliWord (singleSitePauli site axis)
  let P := pauliWord p
  simp only [pauliStateFeature, HermitianMat.inner_eq_re_trace]
  change (P * (U * ρ.m * U.conjTranspose)).trace.re =
    (pauliConjugationSign axis (p site)).re * (P * ρ.m).trace.re
  have hStar : U.conjTranspose = U := word_adjoint _
  have hTrace : (P * (U * ρ.m * U)).trace = (U * P * U * ρ.m).trace := by
    rw [← mul_assoc P (U * ρ.m) U, Matrix.trace_mul_comm (P * (U * ρ.m)) U]
    simp only [mul_assoc]
  rw [hStar, hTrace]
  change (pauliWord (singleSitePauli site axis) * pauliWord p *
      pauliWord (singleSitePauli site axis) * ρ.m).trace.re = _
  rw [pauli_word_conjugate_single_site, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, pauli_conjugation_sign_im, zero_mul, sub_zero]

/-- Under local Pauli invariance, distinct Pauli-word Born features have
zero averaged cross-moment. The invariance comes from the Pauli subgroup
of the local Clifford operations. -/
theorem pauli_cross_moment_eq_zero {n : ℕ} [MeasurableSpace (MState (Reg n))]
    (μ : Measure (MState (Reg n)))
    (hInvariant : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) μ μ)
    (p q : Fin n → Fin 4) (hpq : p ≠ q)
    (hMeasP : AEMeasurable (pauliStateFeature p) μ)
    (hMeasQ : AEMeasurable (pauliStateFeature q) μ) :
    (∫ ρ, pauliStateFeature p ρ * pauliStateFeature q ρ ∂μ) = 0 := by
  have hi : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hpq (funext h)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨axis, hSign⟩ := exists_pauli_conjugation_separating hi
  let rotate := fun ρ : MState (Reg n) => ρ.uConj (singleSitePauliUnitary i axis)
  have hInv := hInvariant i axis
  let f := fun ρ => pauliStateFeature p ρ * pauliStateFeature q ρ
  have hIntegral := integral_map (μ := μ) hInv.measurable.aemeasurable
    (f := f) (by rw [hInv.map_eq]; exact (hMeasP.mul hMeasQ).aestronglyMeasurable)
  rw [hInv.map_eq] at hIntegral
  have hReal := congrArg Complex.re hSign
  rw [Complex.mul_re, pauli_conjugation_sign_im, zero_mul, sub_zero, Complex.neg_re,
    Complex.one_re] at hReal
  have hNeg (ρ : MState (Reg n)) : f (rotate ρ) = -f ρ := by
    change pauliStateFeature p (rotate ρ) * pauliStateFeature q (rotate ρ) = _
    simp only [rotate, pauli_state_feature_local_conjugation]
    rw [mul_mul_mul_comm, hReal, neg_one_mul]
  change (∫ ρ, f ρ ∂μ) = ∫ ρ, f (rotate ρ) ∂μ at hIntegral
  simp only [hNeg, integral_neg] at hIntegral
  change (∫ ρ, f ρ ∂μ) = 0
  linarith

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
