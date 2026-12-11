module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.CliffordMomentBound

/-! The training filter from Algorithm 1 and its coefficient error. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-- The coefficient rescaling and both filters from Algorithm 1. The
Pauli one-norm of the output observable is supplied as the scale. -/
noncomputable def thresholdedPauliEstimate (weight : ℕ) (accuracy scale estimate : ℝ) : ℝ :=
  let r := (3 : ℝ)^weight
  if 2 * accuracy < r⁻¹ ∧ 2 * Real.sqrt r * accuracy * scale < |estimate| then
    r * estimate
  else 0

/-- A valid attenuated estimate gives an explicit error bound after the
paper's coefficient rescaling and thresholding. The two terms in the
maximum cover the attenuation filter and the empirical-value filter. -/
theorem thresholded_pauli_estimate_error_le (weight : ℕ)
    (coefficient accuracy scale bound estimate : ℝ)
    (hAccuracy : 0 ≤ accuracy) (hScale : 0 ≤ scale) (hCoefficient : |coefficient| ≤ bound)
    (hEstimate : |coefficient * ((3 : ℝ)^weight)⁻¹ - estimate| ≤ accuracy) :
    let r := (3 : ℝ)^weight
    |coefficient - thresholdedPauliEstimate weight accuracy scale estimate| ≤
      r * accuracy * max (2 * bound) (1 + 2 * Real.sqrt r * scale) := by
  intro r
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : 0 ≤ r * accuracy := mul_nonneg hr.le hAccuracy
  have hFilter : 1 ≤ 1 + 2 * Real.sqrt r * scale :=
    le_add_of_nonneg_right (by positivity)
  have hScaled : |coefficient - r * estimate| ≤ r * accuracy := by
    have hRewrite : coefficient - r * estimate = r * (coefficient * r⁻¹ - estimate) := by
      rw [mul_sub, ← mul_assoc, mul_comm r coefficient, mul_assoc,
        mul_inv_cancel₀ hr.ne', mul_one]
    rw [hRewrite, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hEstimate hr.le
  change |coefficient - (if 2 * accuracy < r⁻¹ ∧
      2 * Real.sqrt r * accuracy * scale < |estimate| then r * estimate else 0)| ≤ _
  by_cases hAttenuation : 2 * accuracy < r⁻¹
  · by_cases hEmpirical : 2 * Real.sqrt r * accuracy * scale < |estimate|
    · rw [ite_eq_left ⟨hAttenuation, hEmpirical⟩]
      exact hScaled.trans (le_mul_of_one_le_right hrδ (hFilter.trans (le_max_right _ _)))
    · rw [ite_eq_right (fun h => hEmpirical h.2)]
      calc
        _ ≤ |coefficient - r * estimate| + |r * estimate - 0| := abs_sub_le _ _ _
        _ ≤ r * accuracy + r * (2 * Real.sqrt r * accuracy * scale) := by
          rw [sub_zero, abs_mul, abs_of_pos hr]
          exact add_le_add hScaled (mul_le_mul_of_nonneg_left (le_of_not_gt hEmpirical) hr.le)
        _ = r * accuracy * (1 + 2 * Real.sqrt r * scale) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hrδ
  · rw [ite_eq_right (fun h => hAttenuation h.1), sub_zero]
    have hProduct : 1 ≤ r * (2 * accuracy) := by
      calc
        1 = r * r⁻¹ := (mul_inv_cancel₀ hr.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hAttenuation) hr.le
    have hBound : 0 ≤ bound := (abs_nonneg _).trans hCoefficient
    calc
      _ ≤ bound := hCoefficient
      _ ≤ r * (2 * accuracy) * bound := le_mul_of_one_le_left hBound hProduct
      _ = r * accuracy * (2 * bound) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hrδ

/-- Apply the paper's filter only to words within the chosen truncation.
The higher-degree predicted coefficients are zero. -/
noncomputable def learnedPauliCoefficient {n : ℕ} {S : Type*} [Fintype S]
    (k : ℕ) (accuracy scale : ℝ) (draw : S → StabilizerDraw n) (reply : S → ℝ)
    (p : Fin n → Fin 4) : ℝ :=
  if pauliWeight p ≤ k then
    thresholdedPauliEstimate (pauliWeight p) accuracy scale
      (empiricalReply (fun s => stabilizerWordFeature p (draw s)) reply)
  else 0

/-- On the event controlling the learned attenuated coefficients, the
actual thresholded predictor obeys a mean-square error bound. -/
theorem learned_pauli_prediction_error_le {n : ℕ} {S : Type*} [Fintype S]
    [MeasurableSpace (MState (Reg n))]
    (μ : Measure (MState (Reg n))) [IsProbabilityMeasure μ]
    (hPauli : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) μ μ)
    (hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) μ μ)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) μ)
    (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ)
    (k : ℕ) (accuracy scale bound : ℝ) (hAccuracy : 0 ≤ accuracy) (hScale : 0 ≤ scale)
    (draw : S → StabilizerDraw n) (reply : S → ℝ)
    (hCoeff : ∀ p, |processPauliCoefficient E O p| ≤ bound)
    (hEstimate : ∀ p, pauliWeight p ≤ k → |processPauliCoefficient E O p *
      ((3 : ℝ)^pauliWeight p)⁻¹ -
      empiricalReply (fun s => stabilizerWordFeature p (draw s)) reply| ≤ accuracy) :
    let error := (3 : ℝ)^k * accuracy * max (2 * bound) (1 + 2 * Real.sqrt ((3 : ℝ)^k) * scale)
    (∫ ρ, (inner ℝ O (E ρ).M - pauliPrediction (learnedPauliCoefficient k accuracy scale draw reply) ρ)^2 ∂μ) ≤
      ∑ p, if pauliWeight p ≤ k then error^2 else
        (2/3 : ℝ)^(k+1) * (processPauliCoefficient E O p)^2 := by
  intro error
  have hBound : 0 ≤ bound := (abs_nonneg _).trans (hCoeff (fun _ => 0))
  have hError : 0 ≤ error := by
    apply mul_nonneg (by positivity)
    exact (by positivity : 0 ≤ 2 * bound).trans (le_max_left _ _)
  apply clifford_channel_prediction_error_le μ hPauli hCycle hMeas E O _ k error hError
  · intro p hw
    rw [learnedPauliCoefficient, ite_eq_left hw]
    have hR : (3 : ℝ)^pauliWeight p ≤ (3 : ℝ)^k :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hw
    refine (thresholded_pauli_estimate_error_le (pauliWeight p) _ _ _ _ _
      hAccuracy hScale (hCoeff p) (hEstimate p hw)).trans ?_
    apply mul_le_mul (mul_le_mul_of_nonneg_right hR hAccuracy) _ _
      (by positivity : 0 ≤ (3 : ℝ)^k * accuracy)
    · refine max_le_max le_rfl (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR) (by norm_num)) hScale
    · exact (by positivity : 0 ≤ 2 * bound).trans (le_max_left _ _)
  · intro p hw
    simp [learnedPauliCoefficient, not_le_of_gt hw]

/-- The thresholded predictor trained with real process queries has an
explicit failure bound on its expected squared prediction error. The
training samples are independent and the input law is locally Clifford
invariant. The tail and the low-degree coefficient errors appear in the
prediction-error threshold. -/
theorem learned_pauli_prediction_failure_le {n : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace (StabilizerDraw n)] [MeasurableSingletonClass (StabilizerDraw n)]
    [MeasurableSpace (MState (Reg n))]
    (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
    (hPauli : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
    (hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) ν)
    (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ) (hO : ‖O.mat‖ ≤ 1)
    (k : ℕ) (accuracy scale bound τ : ℝ) (hScale : 0 ≤ scale) (hτ : 0 ≤ τ)
    (hMargin : 0 ≤ accuracy - τ) (hCoeff : ∀ p, |processPauliCoefficient E O p| ≤ bound)
    (reply : (S → StabilizerDraw n) → S → ℝ)
    (hReply : ∀ draw s, (stabilizerProcessQuery O hO τ hτ (draw s)).accepts E (reply draw s)) :
    let μ := Measure.pi (fun _ : S => stabilizerDrawLaw n)
    let error := (3 : ℝ)^k * accuracy * max (2 * bound) (1 + 2 * Real.sqrt ((3 : ℝ)^k) * scale)
    let budget := ∑ p, if pauliWeight p ≤ k then error^2 else
      (2/3 : ℝ)^(k+1) * (processPauliCoefficient E O p)^2
    μ.real {draw | budget < ∫ ρ, (inner ℝ O (E ρ).M -
      pauliPrediction (learnedPauliCoefficient k accuracy scale draw (reply draw)) ρ)^2 ∂ν} ≤
      (Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} : ℝ) *
        (2 * Real.exp (-(Fintype.card S : ℝ) * (accuracy - τ)^2 / 2)) := by
  intro μ error budget
  let L := {p : Fin n → Fin 4 // pauliWeight p ≤ k}
  let bad := {draw : S → StabilizerDraw n | ∃ p : L, accuracy <
    |processPauliCoefficient E O p.val * (1/3 : ℝ)^pauliWeight p.val -
      empiricalReply (fun s => stabilizerWordFeature p.val (draw s)) (reply draw)|}
  have hAccuracy : 0 ≤ accuracy := by linarith
  calc
    _ ≤ μ.real bad := by
      apply measureReal_mono _ (measure_ne_top μ _)
      intro draw hDraw
      by_contra hBad
      have hEstimate (p : Fin n → Fin 4) (hp : pauliWeight p ≤ k) :
          |processPauliCoefficient E O p * ((3 : ℝ)^pauliWeight p)⁻¹ -
            empiricalReply (fun s => stabilizerWordFeature p (draw s)) (reply draw)| ≤ accuracy := by
        apply le_of_not_gt
        intro h
        exact hBad ⟨⟨p, hp⟩, by simpa only [one_div, inv_pow] using h⟩
      have h := learned_pauli_prediction_error_le ν hPauli hCycle hMeas E O k accuracy scale bound
        hAccuracy hScale draw (reply draw) hCoeff hEstimate
      exact (not_lt_of_ge h) hDraw
    _ ≤ _ := stabilizer_training_failure_le E O hO (fun p : L => p.val)
      reply accuracy τ hτ hMargin hReply

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
