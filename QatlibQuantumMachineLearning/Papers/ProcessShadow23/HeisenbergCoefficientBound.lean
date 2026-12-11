module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliTrainingResources
public import QuantumInfo.ForMathlib.HermitianMat.CFC
import QatlibQuantumMachineLearning.Concepts.PauliOverlap.Parseval

/-! Normalization of the Heisenberg Pauli coefficients used in prediction. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open QatlibQuantumMachineLearning.Concepts.PauliOverlap (sum_sq_pauli_overlaps)
open MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

private theorem hermitian_cfc_nonneg_iff {I : Type*} [Fintype I] [DecidableEq I]
    (A : HermitianMat I ℂ) (f : ℝ → ℝ) :
    0 ≤ A.cfc f ↔ ∀ i, 0 ≤ f (A.H.eigenvalues i) := by
  rw [HermitianMat.zero_le_iff, (A.cfc f).H.posSemidef_iff_eigenvalues_nonneg]
  obtain ⟨e, he⟩ := HermitianMat.cfc_eigenvalues (f := f) A
  rw [he]
  constructor
  · intro h i
    simpa using h (e.symm i)
  · intro h i
    exact h (e i)

private theorem hermitian_abs_eigenvalues_le_one_iff {I : Type*} [Fintype I] [DecidableEq I]
    (A : HermitianMat I ℂ) :
    (∀ i, |A.H.eigenvalues i| ≤ 1) ↔ (-1 ≤ A ∧ A ≤ 1) := by
  have hOne : A.cfc (fun _ => 1) = 1 := by simp
  have hSub : A.cfc (fun t => 1 - t) = 1 - A := by
    rw [HermitianMat.cfc_sub_apply, hOne, HermitianMat.cfc_id']
  have hAdd : A.cfc (fun t => t + 1) = A + 1 := by
    rw [HermitianMat.cfc_add_apply, hOne, HermitianMat.cfc_id']
  have hUpper : A ≤ 1 ↔ ∀ i, A.H.eigenvalues i ≤ 1 := by
    rw [← sub_nonneg, ← hSub, hermitian_cfc_nonneg_iff]
    simp [sub_nonneg]
  have hLower : -1 ≤ A ↔ ∀ i, -1 ≤ A.H.eigenvalues i := by
    rw [← sub_nonneg, sub_neg_eq_add, ← hAdd, hermitian_cfc_nonneg_iff]
    constructor <;> intro h i <;> have hi := h i <;> linarith
  rw [hLower, hUpper, ← forall_and]
  simp [abs_le]

/-- Norm-one output observables have squared Heisenberg Pauli
coefficients summing to at most one, for every physical channel. -/
theorem process_pauli_coefficient_squares_le_one {n : ℕ}
    (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ) (hO : ‖O.mat‖ ≤ 1) :
    (∑ p, (processPauliCoefficient E O p)^2) ≤ 1 := by
  have hOOrder := (hermitian_abs_eigenvalues_le_one_iff O).mp (fun i => by
    have h := spectrum.norm_le_norm_of_mem (O.H.eigenvalues_mem_spectrum_real i)
    rw [Real.norm_eq_abs] at h
    exact h.trans hO)
  let H := E.dual O
  have hLower : -1 ≤ H := by
    simpa only [map_neg, map_one] using ContinuousOrderHomClass.map_monotone E.dual hOOrder.1
  have hUpper : H ≤ 1 := by
    simpa only [map_one] using ContinuousOrderHomClass.map_monotone E.dual hOOrder.2
  have hBound := (hermitian_abs_eigenvalues_le_one_iff H).mpr ⟨hLower, hUpper⟩
  have hTrace : (H.mat * H.mat).trace.re ≤ (2 : ℝ)^n := by
    change RCLike.re (H.mat * H.mat).trace ≤ _
    rw [← HermitianMat.inner_eq_re_trace H H, real_inner_self_eq_norm_sq,
      HermitianMat.norm_eq_sum_eigenvalues_sq]
    calc
      _ ≤ ∑ _i : Reg n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
        simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hBound i))
      _ = _ := by simp [Reg]
  have hFactor : (1/2 : ℝ)^n * (2 : ℝ)^n = 1 := by
    rw [← mul_pow]
    norm_num
  simp_rw [processPauliCoefficient, mul_pow, HermitianMat.inner_eq_re_trace, ← Finset.mul_sum]
  change ((1/2 : ℝ)^n)^2 * (∑ p, ((pauliWord p * H.mat).trace.re)^2) ≤ _
  rw [sum_sq_pauli_overlaps H.mat H.H, pow_two, mul_assoc,
    ← mul_assoc ((1/2 : ℝ)^n) ((2 : ℝ)^n) (H.mat * H.mat).trace.re, hFactor, one_mul]
  exact (mul_le_mul_of_nonneg_left hTrace (by positivity)).trans_eq hFactor

/-- Each individual Heisenberg Pauli coefficient is bounded by one
under the paper's output-observable norm assumption. -/
theorem process_pauli_coefficient_abs_le_one {n : ℕ}
    (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ) (hO : ‖O.mat‖ ≤ 1)
    (p : Fin n → Fin 4) : |processPauliCoefficient E O p| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).1
  simpa only [sq_abs, one_pow] using
    (Finset.single_le_sum (fun q _ => sq_nonneg (processPauliCoefficient E O q))
      (Finset.mem_univ p)).trans (process_pauli_coefficient_squares_le_one E O hO)

/-- The Pauli one-norm of the measured observable, used by the empirical
coefficient filter in Algorithm 1. -/
noncomputable def observablePauliOneNorm {n : ℕ} (O : HermitianMat (Reg n) ℂ) : ℝ :=
  ∑ p, |(1/2 : ℝ)^n * inner ℝ (pauliObservable p) O|

private theorem channel_prediction_budget_le {n : ℕ}
    (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ) (hO : ‖O.mat‖ ≤ 1)
    (k : ℕ) (error : ℝ) :
    (∑ p, if pauliWeight p ≤ k then error^2 else
      (2/3 : ℝ)^(k+1) * (processPauliCoefficient E O p)^2) ≤
      ((k+1) * (3 * max n 1)^k : ℕ) * error^2 + (2/3 : ℝ)^(k+1) := by
  let W := Fin n → Fin 4
  let low := Finset.univ.filter (fun p : W => pauliWeight p ≤ k)
  let tail := (2/3 : ℝ)^(k+1)
  let square p := (processPauliCoefficient E O p)^2
  have hTail : 0 ≤ tail := by dsimp [tail]; positivity
  have hCard : low.card = Fintype.card {p : W // pauliWeight p ≤ k} := by
    let e : low ≃ {p : W // pauliWeight p ≤ k} :=
      Equiv.subtypeEquivRight (fun p => by simp [low])
    rw [← Fintype.card_coe, Fintype.card_congr e]
  calc
    _ = (∑ p : W, if pauliWeight p ≤ k then error^2 else 0) +
        (∑ p : W, if pauliWeight p ≤ k then 0 else tail * square p) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp [tail, square]
    _ ≤ ((k+1) * (3 * max n 1)^k : ℕ) * error^2 + tail := by
      apply add_le_add
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change (low.card : ℝ) * error^2 ≤ _
        rw [hCard]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_low_degree_pauli_le n k)
          (sq_nonneg _)
      · calc
          _ ≤ ∑ p : W, tail * square p := by
            apply Finset.sum_le_sum
            intro p _
            split_ifs
            · exact mul_nonneg hTail (sq_nonneg _)
            · exact le_rfl
          _ = tail * ∑ p : W, square p := (Finset.mul_sum ..).symm
          _ ≤ tail := by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (process_pauli_coefficient_squares_le_one E O hO) hTail

/-- For one output observable, the actual thresholded Algorithm 1
predictor obeys a finite confidence guarantee with an explicit sample
condition, observable Pauli one-norm, and truncation error. -/
theorem learned_channel_prediction_failure_le_delta {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace (StabilizerDraw n)] [MeasurableSingletonClass (StabilizerDraw n)]
    [MeasurableSpace (MState (Reg n))]
    (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
    (hPauli : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
    (hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) ν)
    (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ) (hO : ‖O.mat‖ ≤ 1)
    (k : ℕ) (accuracy τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 < δ) (hMargin : 0 ≤ accuracy - τ)
    (hSamples : Real.log (2 * ((k+1) * (3 * max n 1)^k : ℕ) / δ) ≤
      (Fintype.card S : ℝ) * (accuracy - τ)^2 / 2)
    (reply : (S → StabilizerDraw n) → S → ℝ)
    (hReply : ∀ draw s, (stabilizerProcessQuery O hO τ hτ (draw s)).accepts E (reply draw s)) :
    let μ := Measure.pi (fun _ : S => stabilizerDrawLaw n)
    let scale := observablePauliOneNorm O
    let error := (3 : ℝ)^k * accuracy * max 2 (1 + 2 * Real.sqrt ((3 : ℝ)^k) * scale)
    let budget := ((k+1) * (3 * max n 1)^k : ℕ) * error^2 + (2/3 : ℝ)^(k+1)
    μ.real {draw | budget < ∫ ρ, (inner ℝ O (E ρ).M -
      pauliPrediction (learnedPauliCoefficient k accuracy scale draw (reply draw)) ρ)^2 ∂ν} ≤ δ := by
  intro μ scale error budget
  let fit draw ρ := (inner ℝ O (E ρ).M -
    pauliPrediction (learnedPauliCoefficient k accuracy scale draw (reply draw)) ρ)^2
  let smaller := ∑ p, if pauliWeight p ≤ k then error^2 else
    (2/3 : ℝ)^(k+1) * (processPauliCoefficient E O p)^2
  have hScale : 0 ≤ scale := by dsimp [scale, observablePauliOneNorm]; positivity
  have hBudget : smaller ≤ budget := channel_prediction_budget_le E O hO k error
  let bad := {draw | smaller < ∫ ρ, fit draw ρ ∂ν}
  calc
    _ ≤ μ.real bad := by
      apply measureReal_mono _ (measure_ne_top μ _)
      intro draw hdraw
      exact lt_of_le_of_lt hBudget hdraw
    _ ≤ (Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} : ℝ) *
        (2 * Real.exp (-(Fintype.card S : ℝ) * (accuracy - τ)^2 / 2)) := by
      simpa only [mul_one] using
        learned_pauli_prediction_failure_le ν hPauli hCycle hMeas E O hO k accuracy scale 1 τ
          hScale hτ hMargin (process_pauli_coefficient_abs_le_one E O hO) reply hReply
    _ ≤ δ := pauli_training_failure_bound_le n k (Fintype.card S) accuracy τ δ hδ hSamples

/-- Run one training batch per output observable and apportion the
failure budget across all batches. The resulting predictors satisfy
their individual finite mean-square budgets simultaneously. -/
theorem learned_channel_batch_failure_le_delta {n : ℕ} {S J : Type*}
    [Fintype S] [Nonempty S] [Fintype J] [Nonempty J]
    [MeasurableSpace (StabilizerDraw n)] [MeasurableSingletonClass (StabilizerDraw n)]
    [MeasurableSpace (MState (Reg n))]
    (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
    (hPauli : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
    (hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) ν)
    (E : CPTPMap (Reg n) (Reg n)) (O : J → HermitianMat (Reg n) ℂ) (hO : ∀ j, ‖(O j).mat‖ ≤ 1)
    (k : ℕ) (accuracy τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 < δ) (hMargin : 0 ≤ accuracy - τ)
    (hSamples : Real.log (2 * ((k+1) * (3 * max n 1)^k : ℕ) / (δ / Fintype.card J)) ≤
      (Fintype.card S : ℝ) * (accuracy - τ)^2 / 2)
    (reply : J → (S → StabilizerDraw n) → S → ℝ)
    (hReply : ∀ j draw s, (stabilizerProcessQuery (O j) (hO j) τ hτ (draw s)).accepts
      E (reply j draw s)) :
    let μ := Measure.pi (fun _ : J => Measure.pi (fun _ : S => stabilizerDrawLaw n))
    let scale := fun j => observablePauliOneNorm (O j)
    let error := fun j => (3 : ℝ)^k * accuracy * max 2 (1 + 2 * Real.sqrt ((3 : ℝ)^k) * scale j)
    let budget := fun j => ((k+1) * (3 * max n 1)^k : ℕ) * (error j)^2 + (2/3 : ℝ)^(k+1)
    μ.real {draw | ∃ j, budget j < ∫ ρ, (inner ℝ (O j) (E ρ).M -
      pauliPrediction (learnedPauliCoefficient k accuracy (scale j) (draw j) (reply j (draw j))) ρ)^2 ∂ν} ≤ δ := by
  intro μ scale error budget
  let μS := Measure.pi (fun _ : S => stabilizerDrawLaw n)
  have hCard : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  let fail (j : J) := {draw : S → StabilizerDraw n | budget j < ∫ ρ, (inner ℝ (O j) (E ρ).M -
    pauliPrediction (learnedPauliCoefficient k accuracy (scale j) draw (reply j draw)) ρ)^2 ∂ν}
  have hFail (j : J) : μS.real (fail j) ≤ δ / Fintype.card J :=
    learned_channel_prediction_failure_le_delta ν hPauli hCycle hMeas E (O j) (hO j) k accuracy τ
      (δ / Fintype.card J) hτ (div_pos hδ hCard) hMargin hSamples (reply j) (hReply j)
  let bad (j : J) := (fun draw : J → S → StabilizerDraw n => draw j) ⁻¹' fail j
  have hPull (j : J) : μ.real (bad j) = μS.real (fail j) := by
    have h := measurePreserving_eval (fun _ : J => μS) j
    have hm : MeasurableSet (fail j) := (Set.to_countable _).measurableSet
    change (μ ((fun draw : J → S → StabilizerDraw n => draw j) ⁻¹' fail j)).toReal = _
    rw [← Measure.map_apply h.measurable hm, h.map_eq]
    rfl
  calc
    _ ≤ μ.real (⋃ j, bad j) := by
      apply measureReal_mono _ (measure_ne_top μ _)
      rintro draw ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    _ ≤ ∑ j, μ.real (bad j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : J, δ / Fintype.card J := by
      apply Finset.sum_le_sum
      intro j _
      rw [hPull j]
      exact hFail j
    _ = δ := by simp [hCard.ne', mul_div_cancel₀]

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
