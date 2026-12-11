module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.HeisenbergCoefficientBound

/-! An explicit accuracy and query calibration for the finite batch bound. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-- The finite upper bound used to count the retained Pauli features. -/
def pauliFeatureCap (n k : ℕ) : ℕ := (k + 1) * (3 * max n 1)^k

/-- A logarithmic degree cut-off for a squared error target ε². -/
noncomputable def calibratedPauliDegree (ε : ℝ) : ℕ :=
  ⌈Real.log (2 / ε^2) / Real.log (3/2)⌉₊

/-- The logarithmic degree cut-off leaves at most half of the squared
prediction-error budget in the high-degree tail. -/
theorem calibrated_pauli_degree_tail_le (ε : ℝ) (hε : 0 < ε) :
    (2/3 : ℝ)^(calibratedPauliDegree ε + 1) ≤ ε^2 / 2 := by
  let k := calibratedPauliDegree ε
  let l := Real.log (3/2)
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hk : Real.log (2 / ε^2) / l ≤ k := Nat.le_ceil _
  have hkProduct := (div_le_iff₀ hl).mp hk
  have hBase : Real.log (2/3) = -l := by
    change Real.log (2/3) = -Real.log (3/2)
    rw [← Real.log_inv]
    congr 1
    norm_num
  have hTarget : Real.log (ε^2 / 2) = -Real.log (2 / ε^2) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, hBase, hTarget, Nat.cast_add, Nat.cast_one]
  change ((k : ℝ) + 1) * -l ≤ -Real.log (2 / ε^2)
  linarith

/-- A uniform coefficient accuracy sufficient for the desired mean-square
error, reserving half of its budget for truncation. -/
noncomputable def calibratedPauliAccuracy (n k : ℕ) (scale ε : ℝ) : ℝ :=
  ε / (Real.sqrt (2 * pauliFeatureCap n k) *
    ((3 : ℝ)^k * max 2 (1 + 2 * Real.sqrt ((3 : ℝ)^k) * scale)))

/-- A sufficient number of stabilizer queries for each observable in a
batch. Taking at least one also covers a vacuous confidence request. -/
noncomputable def stabilizerQuerySamples (n k observables : ℕ) (accuracy δ : ℝ) : ℕ :=
  max 1 ⌈2 * Real.log (2 * pauliFeatureCap n k / (δ / observables)) / (accuracy / 2)^2⌉₊

/-- For a uniform bound on the observable Pauli one-norms, the calibrated
finite Algorithm 1 predictor attains the specified
mean-square target simultaneously for the batch. The training cost is
one query for each observable and each sample index, with tolerance
one half of the calibrated coefficient accuracy. -/
theorem calibrated_pauli_batch_prediction_of_scale {n : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    [MeasurableSpace (StabilizerDraw n)] [MeasurableSingletonClass (StabilizerDraw n)]
    [MeasurableSpace (MState (Reg n))]
    (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
    (hPauli : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
    (hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) ν)
    (E : CPTPMap (Reg n) (Reg n)) (O : J → HermitianMat (Reg n) ℂ) (hO : ∀ j, ‖(O j).mat‖ ≤ 1)
    (scale : ℝ) (hScale : ∀ j, observablePauliOneNorm (O j) ≤ scale)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let k := calibratedPauliDegree ε
    let accuracy := calibratedPauliAccuracy n k scale ε
    let τ := accuracy / 2
    let S := Fin (stabilizerQuerySamples n k (Fintype.card J) accuracy δ)
    let μ := Measure.pi (fun _ : J => Measure.pi (fun _ : S => stabilizerDrawLaw n))
    ∀ reply : J → (S → StabilizerDraw n) → S → ℝ,
      (∀ (hτ : 0 ≤ τ) j draw s, (stabilizerProcessQuery (O j) (hO j) τ hτ (draw s)).accepts
        E (reply j draw s)) →
      μ.real {draw | ∃ j, ε^2 < ∫ ρ, (inner ℝ (O j) (E ρ).M -
        pauliPrediction (learnedPauliCoefficient k accuracy (observablePauliOneNorm (O j))
          (draw j) (reply j (draw j))) ρ)^2 ∂ν} ≤ δ := by
  intro k accuracy τ S μ reply hReply
  have hTail : (2/3 : ℝ)^(k+1) ≤ ε^2/2 := calibrated_pauli_degree_tail_le ε hε
  let count : ℝ := pauliFeatureCap n k
  let base : ℝ := (3 : ℝ)^k
  let factor := base * max 2 (1 + 2 * Real.sqrt base * scale)
  let root := Real.sqrt (2 * count)
  have hCountN : 0 < pauliFeatureCap n k := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hCount : 0 < count := by
    change 0 < (pauliFeatureCap n k : ℝ)
    exact_mod_cast hCountN
  have hBase : 0 < base := by dsimp [base]; positivity
  have hFactor : 0 < factor := mul_pos hBase ((by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _))
  have hRoot : 0 < root := Real.sqrt_pos.2 (by positivity)
  have hAccuracy : 0 < accuracy := div_pos hε (mul_pos hRoot hFactor)
  have hτ : 0 ≤ τ := div_nonneg hAccuracy.le (by norm_num)
  have hMargin : accuracy - τ = accuracy / 2 := by change accuracy - accuracy/2 = _; ring
  have hMarginPos : 0 < accuracy - τ := by rw [hMargin]; positivity
  have hS : Nonempty S := by
    apply Fin.pos_iff_nonempty.mp
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hSamples : Real.log (2 * count / (δ / Fintype.card J)) ≤
      (Fintype.card S : ℝ) * (accuracy - τ)^2 / 2 := by
    have hCeil := Nat.le_ceil (2 * Real.log (2 * count / (δ / Fintype.card J)) / (accuracy/2)^2)
    have hMax : (⌈2 * Real.log (2 * count / (δ / Fintype.card J)) / (accuracy/2)^2⌉₊ : ℝ) ≤
        Fintype.card S := by
      have hCardS : Fintype.card S = stabilizerQuerySamples n k (Fintype.card J) accuracy δ :=
        Fintype.card_fin _
      rw [hCardS]
      dsimp only [stabilizerQuerySamples, count]
      exact_mod_cast le_max_right 1 _
    have hBound := hCeil.trans hMax
    rw [← hMargin, div_le_iff₀ (sq_pos_of_pos hMarginPos)] at hBound
    linarith
  let budget j := count * (base * accuracy *
    max 2 (1 + 2 * Real.sqrt base * observablePauliOneNorm (O j)))^2 + (2/3 : ℝ)^(k+1)
  have hBudget (j : J) : budget j ≤ ε^2 := by
    have hSmall (j : J) : 0 ≤ base * accuracy *
        max 2 (1 + 2 * Real.sqrt base * observablePauliOneNorm (O j)) :=
      mul_nonneg (mul_nonneg hBase.le hAccuracy.le) ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _))
    have hErr : base * accuracy * max 2 (1 + 2 * Real.sqrt base * observablePauliOneNorm (O j)) ≤
        factor * accuracy := by
      unfold factor
      rw [mul_right_comm base _ accuracy]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hBase.le hAccuracy.le)
      exact max_le_max le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hScale j) (by positivity)))
    have hErrSq := (sq_le_sq₀ (hSmall j) (mul_nonneg hFactor.le hAccuracy.le)).2 hErr
    have hExact : count * (factor * accuracy)^2 = ε^2/2 := by
      have hVal : factor * accuracy = ε/root := by
        change factor * (ε / (root * factor)) = ε / root
        field_simp
      have hSq : root^2 = 2 * count := Real.sq_sqrt (by positivity)
      rw [hVal, div_pow, hSq]
      field_simp
    exact (add_le_add (mul_le_mul_of_nonneg_left hErrSq hCount.le) hTail).trans_eq (by
      rw [hExact]; ring)
  let bad := {draw : J → S → StabilizerDraw n | ∃ j, budget j <
    ∫ ρ, (inner ℝ (O j) (E ρ).M -
      pauliPrediction (learnedPauliCoefficient k accuracy (observablePauliOneNorm (O j))
        (draw j) (reply j (draw j))) ρ)^2 ∂ν}
  calc
    _ ≤ μ.real bad := by
      apply measureReal_mono _ (measure_ne_top μ _)
      rintro draw ⟨j, hj⟩
      exact ⟨j, lt_of_le_of_lt (hBudget j) hj⟩
    _ ≤ δ := learned_channel_batch_failure_le_delta ν hPauli hCycle hMeas E O hO k
      accuracy τ δ hτ hδ hMarginPos.le hSamples reply (hReply hτ)

/-- The calibrated finite Algorithm 1 predictor attains the specified
mean-square target simultaneously for the batch. The training cost is
one query for each observable and each sample index, with tolerance
one half of the calibrated coefficient accuracy. -/
theorem calibrated_pauli_batch_prediction {n : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    [MeasurableSpace (StabilizerDraw n)] [MeasurableSingletonClass (StabilizerDraw n)]
    [MeasurableSpace (MState (Reg n))]
    (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
    (hPauli : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
    (hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) ν)
    (E : CPTPMap (Reg n) (Reg n)) (O : J → HermitianMat (Reg n) ℂ) (hO : ∀ j, ‖(O j).mat‖ ≤ 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let k := calibratedPauliDegree ε
    let scale := ∑ j, observablePauliOneNorm (O j)
    let accuracy := calibratedPauliAccuracy n k scale ε
    let τ := accuracy / 2
    let S := Fin (stabilizerQuerySamples n k (Fintype.card J) accuracy δ)
    let μ := Measure.pi (fun _ : J => Measure.pi (fun _ : S => stabilizerDrawLaw n))
    ∀ reply : J → (S → StabilizerDraw n) → S → ℝ,
      (∀ (hτ : 0 ≤ τ) j draw s, (stabilizerProcessQuery (O j) (hO j) τ hτ (draw s)).accepts
        E (reply j draw s)) →
      μ.real {draw | ∃ j, ε^2 < ∫ ρ, (inner ℝ (O j) (E ρ).M -
        pauliPrediction (learnedPauliCoefficient k accuracy (observablePauliOneNorm (O j))
          (draw j) (reply j (draw j))) ρ)^2 ∂ν} ≤ δ := by
  refine calibrated_pauli_batch_prediction_of_scale ν hPauli hCycle hMeas E O hO _ ?_ ε δ hε hδ
  intro j
  apply Finset.single_le_sum _ (Finset.mem_univ j)
  intro i _
  unfold observablePauliOneNorm
  positivity

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
