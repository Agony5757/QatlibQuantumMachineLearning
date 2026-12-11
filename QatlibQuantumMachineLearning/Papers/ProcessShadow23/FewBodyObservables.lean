module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.LocalObservableBudget

/-! Embed actual few-body Hermitian observables in the Pauli-degree bound. -/

@[expose] public section

set_option autoImplicit false


namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord pauliCoefficient word_expansion)
open MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator RealInnerProductSpace

variable {n : ℕ}

/-- Extending by identities creates no active site in the complement. -/
theorem pauli_weight_extend_le_card (sites : Finset (Fin n)) (p : Fin sites.card → Fin 4) :
    pauliWeight (extendPauliSupport sites p) ≤ sites.card := by
  apply Finset.card_le_card
  intro i hi
  have hNonzero := (Finset.mem_filter.mp hi).2
  by_contra hOutside
  exact hNonzero (by simp [extendPauliSupport, hOutside])

/-- Lift a Hermitian observable acting on the selected sites to the
whole register by taking its tensor product with the complementary
identity. -/
noncomputable def embedFewBody (sites : Finset (Fin n)) (A : HermitianMat (Reg sites.card) ℂ) :
    HermitianMat (Reg n) ℂ :=
  (A.kronecker (1 : HermitianMat ({i : Fin n // i ∉ sites} → Bool) ℂ)).reindex
    (splitPauliSupport sites).symm

/-- The real coefficient in the Pauli expansion of a local matrix. -/
noncomputable def localPauliCoefficient {m : ℕ} (A : HermitianMat (Reg m) ℂ)
    (p : Fin m → Fin 4) : ℝ :=
  (1/2 : ℝ)^m * inner ℝ (pauliObservable p) A

/-- The embedded observable expands using only the local Pauli words
with identities outside the indicated sites. -/
theorem embedded_few_body_pauli_expansion (sites : Finset (Fin n))
    (A : HermitianMat (Reg sites.card) ℂ) :
    embedFewBody sites A =
      ∑ p, localPauliCoefficient A p • pauliObservable (extendPauliSupport sites p) := by
  let W := Fin sites.card → Fin 4
  have hCoeff (p : W) : (localPauliCoefficient A p : ℂ) = pauliCoefficient A.mat p := by
    simp only [localPauliCoefficient, pauliCoefficient, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    simp only [← RCLike.ofReal_eq_complex_ofReal, HermitianMat.inner_eq_trace_rc]
    rfl
  apply HermitianMat.ext
  ext x y
  rw [HermitianMat.mat_finset_sum, Matrix.sum_apply]
  simp only [HermitianMat.mat_smul, Matrix.smul_apply]
  change
    (A.mat ⊗ₖ (1 : Matrix ({i : Fin n // i ∉ sites} → Bool)
      ({i : Fin n // i ∉ sites} → Bool) ℂ))
      (splitPauliSupport sites x) (splitPauliSupport sites y) =
    ∑ p : W, (localPauliCoefficient A p : ℂ) * pauliWord (extendPauliSupport sites p) x y
  simp_rw [hCoeff, extend_pauli_support_entries, Matrix.kroneckerMap_apply]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun M : Matrix (Reg sites.card) (Reg sites.card) ℂ =>
      M (splitPauliSupport sites x).1 (splitPauliSupport sites y).1) (word_expansion A.mat)

/-- A general Hermitian few-body observable embedded by the identity
has Pauli degree bounded by the number of sites on which it acts. -/
theorem embedded_few_body_in_degree {κ : ℕ} (sites : Finset (Fin n))
    (A : HermitianMat (Reg sites.card) ℂ) (hSites : sites.card ≤ κ) :
    embedFewBody sites A ∈ pauliDegreeSubspace n κ := by
  rw [embedded_few_body_pauli_expansion]
  exact sum_pauli_smul_mem_degree _ _ _ (fun p _ =>
    (pauli_weight_extend_le_card sites p).trans hSites)

/-- The Pauli-degree bound also holds for a finite sum of arbitrary
Hermitian terms on supports of at most κ sites. -/
theorem sum_embedded_few_body_in_degree {κ : ℕ} {I : Type*} (terms : Finset I)
    (sites : I → Finset (Fin n)) (A : ∀ i, HermitianMat (Reg (sites i).card) ℂ)
    (hSites : ∀ i ∈ terms, (sites i).card ≤ κ) :
    (∑ i ∈ terms, embedFewBody (sites i) (A i)) ∈ pauliDegreeSubspace n κ := by
  exact Submodule.sum_mem _ (fun i hi => embedded_few_body_in_degree (sites i) (A i) (hSites i hi))

/-- For observables written as sums of actual few-body Hermitian terms,
Algorithm 1 attains the source mean-square target with confidence
at least one minus δ using the uniform local query calibration. -/
theorem calibrated_few_body_pauli_batch_prediction {n κ : ℕ} {J : Type*}
    [Fintype J] [Nonempty J] [MeasurableSpace (StabilizerDraw n)]
    [MeasurableSingletonClass (StabilizerDraw n)] [MeasurableSpace (MState (Reg n))]
    (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
    (hPauli : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
    (hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) ν)
    (E : CPTPMap (Reg n) (Reg n)) (O : J → HermitianMat (Reg n) ℂ)
    (hO : ∀ j, ‖(O j).mat‖ ≤ 1) {I : J → Type*} (terms : ∀ j, Finset (I j))
    (sites : ∀ j, I j → Finset (Fin n))
    (localObs : ∀ j i, HermitianMat (Reg (sites j i).card) ℂ)
    (hSites : ∀ j i, i ∈ terms j → (sites j i).card ≤ κ)
    (hExpansion : ∀ j, O j = ∑ i ∈ terms j, embedFewBody (sites j i) (localObs j i))
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let k := calibratedPauliDegree ε
    let accuracy := calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε
    let τ := accuracy / 2
    let S := Fin (stabilizerQuerySamples n k (Fintype.card J) accuracy δ)
    let μ := Measure.pi (fun _ : J => Measure.pi (fun _ : S => stabilizerDrawLaw n))
    ∀ reply : J → (S → StabilizerDraw n) → S → ℝ,
      (∀ (hτ : 0 ≤ τ) j draw s, (stabilizerProcessQuery (O j) (hO j) τ hτ (draw s)).accepts
        E (reply j draw s)) →
      μ.real {draw | ∃ j, ε^2 < ∫ ρ, (inner ℝ (O j) (E ρ).M -
        pauliPrediction (learnedPauliCoefficient k accuracy (observablePauliOneNorm (O j))
          (draw j) (reply j (draw j))) ρ)^2 ∂ν} ≤ δ := by
  have hLocal (j : J) : O j ∈ pauliDegreeSubspace n κ := by
    rw [hExpansion j]
    exact sum_embedded_few_body_in_degree (terms j) (sites j) (localObs j) (hSites j)
  exact calibrated_local_pauli_batch_prediction ν hPauli hCycle hMeas E O hO hLocal ε δ hε hδ

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
