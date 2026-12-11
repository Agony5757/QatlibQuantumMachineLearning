module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.SecondMoment
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! First and two-copy conjugation moments of a probability design. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

open MeasureTheory
open scoped Matrix Kronecker

variable {N : Type*} [Fintype N] [DecidableEq N]
variable [MeasurableSpace (Matrix.unitaryGroup N ℂ)]

/-- The first matrix-entry moment of a continuous or discrete unitary
ensemble, with the integrability used in taking its average. -/
def MatchesFirstMomentMeasure (μ : Measure (Matrix.unitaryGroup N ℂ)) : Prop :=
  ∀ (H : Matrix N N ℂ) (i j : N),
    Integrable (fun v : Matrix.unitaryGroup N ℂ =>
      ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose) i j) μ ∧
    (∫ v : Matrix.unitaryGroup N ℂ, ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose) i j ∂μ) =
      (H.trace / Fintype.card N : ℂ) * (1 : Matrix N N ℂ) i j

/-- The raw two-copy moments in Eq. (A1), expressed as expectations of the
unitary matrix entries. No formula for the response variance is assumed. -/
def MatchesSecondMomentMeasure (μ : Measure (Matrix.unitaryGroup N ℂ)) : Prop :=
  1 < Fintype.card N ∧
  ∀ i j a b : N × N,
    let entry := fun v : Matrix.unitaryGroup N ℂ =>
      let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)
      W i a * star (W j b)
    Integrable entry μ ∧ (∫ v, entry v ∂μ) = haarSecondEntry i j a b

private theorem integral_trace_product {I : Type*} [Fintype I]
    {μ : Measure (Matrix.unitaryGroup N ℂ)}
    (A : Matrix.unitaryGroup N ℂ → Matrix I I ℂ) (B : Matrix I I ℂ)
    (hA : ∀ i j, Integrable (fun v => A v i j) μ) :
    (∫ v, (A v * B).trace ∂μ) =
      ((Matrix.of fun i j => ∫ v, A v i j ∂μ) * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  have h (i j) : Integrable (fun v => A v i j * B j i) μ := (hA i j).mul_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  simp_rw [integral_finsetSum _ (fun j _ => h _ j), integral_mul_const]

/-- A traceless observable has zero average conjugation response whenever
the target distribution matches the first Haar moment. -/
theorem integral_traceless_response_eq_zero {μ : Measure (Matrix.unitaryGroup N ℂ)}
    (hMoment : MatchesFirstMomentMeasure μ) (H B : Matrix N N ℂ) (hB : B.trace = 0) :
    (∫ v, ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose * B).trace.re ∂μ) = 0 := by
  let A (v : Matrix.unitaryGroup N ℂ) := (v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose
  have hA (i j : N) : Integrable (fun v => A v i j) μ := (hMoment H i j).1
  have hTrace : Integrable (fun v => (A v * B).trace) μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hA i j).mul_const _
  change (∫ v, Complex.reCLM ((A v * B).trace) ∂μ) = 0
  rw [Complex.reCLM.integral_comp_comm hTrace, integral_trace_product A B hA]
  have hTwirl : (Matrix.of fun i j => ∫ v, A v i j ∂μ) = (H.trace / Fintype.card N : ℂ) • 1 := by
    ext i j
    exact (hMoment H i j).2
  rw [hTwirl, Matrix.smul_mul, one_mul, Matrix.trace_smul, hB, smul_zero, map_zero]

/-- Entrywise integral of the two-copy conjugation, using the physical
Kronecker square of the target. -/
noncomputable def twoCopyTwirlMeasure (μ : Measure (Matrix.unitaryGroup N ℂ))
    (K : Matrix (N × N) (N × N) ℂ) : Matrix (N × N) (N × N) ℂ :=
  Matrix.of fun i j => ∫ v,
    let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)
    (W * K * W.conjTranspose) i j ∂μ

omit [DecidableEq N] [MeasurableSpace (Matrix.unitaryGroup N ℂ)] in
private theorem two_copy_conjugation_entry (V : Matrix N N ℂ)
    (K : Matrix (N × N) (N × N) ℂ) (i j : N × N) :
    let W := V ⊗ₖ V
    (W * K * W.conjTranspose) i j = ∑ a, ∑ b, K a b * (W i a * star (W j b)) := by
  intro W
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem integrable_two_copy_entry {μ : Measure (Matrix.unitaryGroup N ℂ)}
    (hMoment : MatchesSecondMomentMeasure μ) (K : Matrix (N × N) (N × N) ℂ) (i j : N × N) :
    Integrable (fun v : Matrix.unitaryGroup N ℂ =>
      let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)
      (W * K * W.conjTranspose) i j) μ := by
  simp_rw [two_copy_conjugation_entry]
  exact integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => (hMoment.2 i j a b).1.const_mul _

set_option maxHeartbeats 600000 in
/-- The raw second moment determines the two-copy conjugation map of the
distribution. The same trace-and-swap formula holds for a finite ensemble. -/
theorem two_copy_twirl_measure_apply {μ : Measure (Matrix.unitaryGroup N ℂ)}
    (hMoment : MatchesSecondMomentMeasure μ) (K : Matrix (N × N) (N × N) ℂ) (i j : N × N) :
    twoCopyTwirlMeasure μ K i j =
      ((K.trace - (∑ a : N × N, K a a.swap) / Fintype.card N) /
        ((Fintype.card N : ℂ)^2 - 1)) * (1 : Matrix (N × N) (N × N) ℂ) i j +
      (((∑ a : N × N, K a a.swap) - K.trace / Fintype.card N) /
        ((Fintype.card N : ℂ)^2 - 1)) * (copySwap : Matrix (N × N) (N × N) ℂ) i j := by
  let W (v : Matrix.unitaryGroup N ℂ) := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)
  let entry (a b : N × N) (v : Matrix.unitaryGroup N ℂ) := W v i a * star (W v j b)
  have hInt (a b : N × N) : Integrable (fun v => K a b * entry a b v) μ :=
    (hMoment.2 i j a b).1.const_mul _
  have hEntry (v : Matrix.unitaryGroup N ℂ) :
      (W v * K * (W v).conjTranspose) i j = ∑ a, ∑ b, K a b * entry a b v := by
    dsimp only [W, entry]
    exact two_copy_conjugation_entry (v : Matrix N N ℂ) K i j
  have hRaw (a b : N × N) : (∫ v, entry a b v ∂μ) = haarSecondEntry i j a b :=
    (hMoment.2 i j a b).2
  have hSum (a : N × N) : (∫ v, ∑ b, K a b * entry a b v ∂μ) =
      ∑ b, K a b * haarSecondEntry i j a b := by
    rw [integral_finsetSum _ (fun b _ => hInt a b)]
    apply Finset.sum_congr rfl
    intro b _
    rw [integral_const_mul, hRaw a b]
  change (∫ v, (W v * K * (W v).conjTranspose) i j ∂μ) = _
  calc
    _ = ∫ v, ∑ a, ∑ b, K a b * entry a b v ∂μ :=
      integral_congr_ae (μ := μ) (Filter.Eventually.of_forall hEntry)
    _ = ∑ a, ∫ v, ∑ b, K a b * entry a b v ∂μ :=
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hInt a b
    _ = ∑ a, ∑ b, K a b * haarSecondEntry i j a b :=
      Finset.sum_congr rfl fun a _ => hSum a
    _ = _ := contract_haar_second_entries K i j

omit [DecidableEq N] [MeasurableSpace (Matrix.unitaryGroup N ℂ)] in
private theorem cross_exchange_trace (H K : Matrix N N ℂ) :
    (∑ a : N × N, (H ⊗ₖ K) a a.swap) = (H * K).trace := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]

omit [MeasurableSpace (Matrix.unitaryGroup N ℂ)] in
private theorem cross_trace_swap_mul (B C : Matrix N N ℂ) :
    ((copySwap : Matrix (N × N) (N × N) ℂ) * (B ⊗ₖ C)).trace = (B * C).trace := by
  rw [Matrix.trace_mul_comm B C, ← cross_exchange_trace C B]
  simp only [Matrix.trace, Matrix.diag]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_apply]
  have hs (b : N × N) : a = b.swap ↔ b = a.swap := by
    constructor <;> intro h <;> simpa using (congrArg Prod.swap h).symm
  simp [copySwap, hs, mul_comm]

set_option maxHeartbeats 600000 in
/-- The crossed second moment of two trace responses to the same target
uses the product trace of their actual traceless tangents. This formula is
the two-copy contraction before the transition-vector rewrite in Eq. (C15). -/
theorem integral_traceless_cross_moment
    {μ : Measure (Matrix.unitaryGroup N ℂ)} (hMoment : MatchesSecondMomentMeasure μ)
    (H K B C : Matrix N N ℂ) (hB : B.trace = 0) :
    (∫ v : Matrix.unitaryGroup N ℂ,
      ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose * B).trace *
      ((v : Matrix N N ℂ) * K * (v : Matrix N N ℂ).conjTranspose * C).trace ∂μ) =
    (((H * K).trace - H.trace * K.trace / Fintype.card N) /
      ((Fintype.card N : ℂ)^2 - 1)) * (B * C).trace := by
  let T := H ⊗ₖ K
  let d := (Fintype.card N : ℂ)
  let α := (H.trace * K.trace - (H * K).trace / d) / (d^2 - 1)
  let β := ((H * K).trace - H.trace * K.trace / d) / (d^2 - 1)
  let A (v : Matrix.unitaryGroup N ℂ) :=
    let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)
    W * T * W.conjTranspose
  have hTwirl : twoCopyTwirlMeasure μ T = α • 1 + β • (copySwap : Matrix (N × N) (N × N) ℂ) := by
    ext i j
    rw [two_copy_twirl_measure_apply hMoment T]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, T, cross_exchange_trace,
      Matrix.trace_kronecker, α, β, d]
  have hResponse (v : Matrix.unitaryGroup N ℂ) :
      ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose * B).trace *
      ((v : Matrix N N ℂ) * K * (v : Matrix N N ℂ).conjTranspose * C).trace =
        (A v * (B ⊗ₖ C)).trace := by
    dsimp only [A, T]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  simp_rw [hResponse]
  calc
    _ = (twoCopyTwirlMeasure μ T * (B ⊗ₖ C)).trace :=
      integral_trace_product A _ (integrable_two_copy_entry hMoment T)
    _ = _ := by
      rw [hTwirl, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, one_mul, Matrix.trace_kronecker, hB, zero_mul, smul_zero, zero_add,
        smul_eq_mul, cross_trace_swap_mul]

set_option maxHeartbeats 600000 in
/-- The integral of the squared trace response follows from the raw Haar
two-copy moment, using the same contraction as the finite design proof. -/
theorem integral_traceless_trace_second_moment {μ : Measure (Matrix.unitaryGroup N ℂ)}
    (hMoment : MatchesSecondMomentMeasure μ) (H B : Matrix N N ℂ) (hB : B.trace = 0) :
    (∫ v : Matrix.unitaryGroup N ℂ,
      ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose * B).trace ^ 2 ∂μ) =
    (((H ^ 2).trace - H.trace ^ 2 / Fintype.card N) /
      ((Fintype.card N : ℂ)^2 - 1)) * (B ^ 2).trace := by
  simpa only [pow_two] using integral_traceless_cross_moment hMoment H H B B hB

/-- Proposition 1 for a probability design. The target-averaged actual
gradient is zero under the first matrix-entry Haar moment. -/
theorem measure_design_mean_gradient_zero (μ : Measure (Matrix.unitaryGroup N ℂ))
    [IsProbabilityMeasure μ] (hMoment : MatchesFirstMomentMeasure μ)
    (H G : Matrix N N ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ) :
    (∫ v, deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ ∂μ) = 0 := by
  simp_rw [(learning_cost_hasDerivAt H G hG U θ ψ hU _).deriv]
  exact integral_traceless_response_eq_zero hMoment H _ (trace_tangent_zero _ _)

set_option maxHeartbeats 600000 in
/-- Equation (9) for a probability measure matching the first and raw
second Haar moments. The derivative is taken on the actual unitary ansatz. -/
theorem measure_design_gradient_variance (μ : Measure (Matrix.unitaryGroup N ℂ))
    [IsProbabilityMeasure μ] (hFirst : MatchesFirstMomentMeasure μ)
    (hSecond : MatchesSecondMomentMeasure μ)
    (H G : Matrix N N ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ) :
    let g := fun v => deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ
    (∫ v, (g v)^2 ∂μ) - (∫ v, g v ∂μ)^2 =
      2 * traceCoefficient H * generatorVariance G ((U θ : Matrix N N ℂ).mulVec ψ) := by
  let χ := (U θ : Matrix N N ℂ).mulVec ψ
  let B := densityTangent G (pureDensity χ)
  have hUnit : (U θ : Matrix N N ℂ).conjTranspose * (U θ : Matrix N N ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (U θ).property
  have hχ : star χ ⬝ᵥ χ = 1 := by
    dsimp only [χ]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUnit,
      Matrix.vecMul_one, hψ]
  dsimp only
  rw [measure_design_mean_gradient_zero μ hFirst H G hG U θ ψ hU,
    zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  simp_rw [(learning_cost_hasDerivAt H G hG U θ ψ hU _).deriv]
  apply Complex.ofReal_injective
  let response (v : Matrix.unitaryGroup N ℂ) :=
    ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose * B).trace
  change (↑(∫ v, (response v).re ^ 2 ∂μ) : ℂ) = _
  calc
    _ = ∫ v, (↑((response v).re ^ 2) : ℂ) ∂μ := integral_complex_ofReal.symm
    _ = ∫ v, (response v)^2 ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro v
      change (↑((response v).re ^ 2) : ℂ) = (response v) ^ 2
      rw [Complex.ofReal_pow]
      exact congrArg (· ^ 2) (generator_trace_response_is_real H G hH hG χ v)
    _ = _ := (integral_traceless_trace_second_moment hSecond H B
      (trace_tangent_zero _ _)).trans (tangent_trace_factor_eq_variance H G hH hG χ hχ)

/-- A finite family of target unitaries gives the weighted sum of their
Dirac measures. Theorems about integration require nonnegative weights. -/
noncomputable def finiteUnitaryTargetMeasure {J : Type*} [Fintype J] (weight : J → ℝ)
    (target : J → Matrix.unitaryGroup N ℂ) : Measure (Matrix.unitaryGroup N ℂ) :=
  ∑ j, ENNReal.ofReal (weight j) • Measure.dirac (target j)

private theorem finite_target_integrable {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [MeasurableSingletonClass (Matrix.unitaryGroup N ℂ)]
    (weight : J → ℝ) (target : J → Matrix.unitaryGroup N ℂ)
    (f : Matrix.unitaryGroup N ℂ → E) :
    Integrable f (finiteUnitaryTargetMeasure weight target) :=
  integrable_finsetSum_measure.mpr fun j _ =>
    (integrable_dirac (a := target j) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- A finite target measure's expectation is exactly the original
weighted sum, including when target unitaries occur more than once. -/
theorem finite_unitary_target_integral {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSingletonClass (Matrix.unitaryGroup N ℂ)]
    (weight : J → ℝ) (target : J → Matrix.unitaryGroup N ℂ) (hw : ∀ j, 0 ≤ weight j)
    (f : Matrix.unitaryGroup N ℂ → E) :
    (∫ v, f v ∂(finiteUnitaryTargetMeasure weight target)) = ∑ j, weight j • f (target j) := by
  unfold finiteUnitaryTargetMeasure
  rw [integral_finsetSum_measure (fun j _ =>
    (integrable_dirac (a := target j) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal, hw]

/-- The probability measure from a normalized nonnegative finite target
ensemble satisfies the ordinary probability mass condition. -/
theorem finite_unitary_target_probability {J : Type*} [Fintype J] (weight : J → ℝ)
    (target : J → Matrix.unitaryGroup N ℂ) (hw : ∀ j, 0 ≤ weight j)
    (hmass : ∑ j, weight j = 1) :
    IsProbabilityMeasure (finiteUnitaryTargetMeasure weight target) := by
  constructor
  rw [finiteUnitaryTargetMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw j), hmass, ENNReal.ofReal_one]

/-- Discrete exact matching of the raw Haar second moment gives the
same identity for the weighted target measure. -/
theorem finite_unitary_targets_match_second_measure {J : Type*} [Fintype J]
    [MeasurableSingletonClass (Matrix.unitaryGroup N ℂ)]
    (weight : J → ℝ) (target : J → Matrix.unitaryGroup N ℂ) (hw : ∀ j, 0 ≤ weight j)
    (hm : MatchesSecondMoment weight target) :
    MatchesSecondMomentMeasure (finiteUnitaryTargetMeasure weight target) := by
  refine ⟨hm.1, fun i j a b => ?_⟩
  let entry (v : Matrix.unitaryGroup N ℂ) :=
    let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)
    W i a * star (W j b)
  refine ⟨finite_target_integrable weight target entry, ?_⟩
  change (∫ v, entry v ∂(finiteUnitaryTargetMeasure weight target)) = _
  rw [finite_unitary_target_integral weight target hw entry]
  simpa only [entry, Complex.real_smul, mul_assoc] using hm.2 i j a b

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
