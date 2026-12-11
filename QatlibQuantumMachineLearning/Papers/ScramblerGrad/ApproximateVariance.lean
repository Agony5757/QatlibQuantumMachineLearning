module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.DensityTwirl
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Centered gradient variance comparisons for approximate unitary designs. -/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder Kronecker

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

private theorem centered_square {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : Continuous g) (a : ℝ) :
    (∫ x, (g x - a)^2 ∂μ) =
      ((∫ x, (g x)^2 ∂μ) - (∫ x, g x ∂μ)^2) + ((∫ x, g x ∂μ) - a)^2 := by
  have h1 : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x => (g x)^2) μ :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : Integrable (fun x => (g x)^2 - (2 * a) * g x) μ :=
    h2.sub (h1.const_mul (2 * a))
  calc
    _ = ∫ x, (g x)^2 - (2 * a) * g x + a^2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    _ = _ := by
      rw [integral_add hsub (integrable_const (a^2)),
        integral_sub h2 (h1.const_mul (2 * a)), integral_const_mul]
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      ring

private theorem centered_variance_order {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (g : X → ℝ) (hg : Continuous g)
    (ε : ℝ)
    (h : ∀ a : ℝ, (1 - ε) * (∫ x, (g x - a)^2 ∂μ) ≤ ∫ x, (g x - a)^2 ∂ν ∧
      (∫ x, (g x - a)^2 ∂ν) ≤ (1 + ε) * (∫ x, (g x - a)^2 ∂μ)) :
    let v (ρ : Measure X) := (∫ x, (g x)^2 ∂ρ) - (∫ x, g x ∂ρ)^2
    (1 - ε) * v μ ≤ v ν ∧ v ν ≤ (1 + ε) * v μ := by
  intro v
  have hLower := (h (∫ x, g x ∂ν)).1
  have hUpper := (h (∫ x, g x ∂μ)).2
  rw [centered_square μ g hg, centered_square ν g hg, sub_self, zero_pow (by decide), add_zero]
    at hLower
  rw [centered_square μ g hg, centered_square ν g hg, sub_self, zero_pow (by decide), add_zero]
    at hUpper
  refine ⟨?_, ?_⟩
  · by_cases hε : ε ≤ 1
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
        (sub_nonneg.mpr hε)).trans hLower
    · have hv (ρ : Measure X) [IsProbabilityMeasure ρ] : 0 ≤ v ρ := by
        have heq := centered_square ρ g hg (∫ x, g x ∂ρ)
        rw [sub_self, zero_pow (by decide), add_zero] at heq
        dsimp only [v]
        rw [← heq]
        exact integral_nonneg (fun _ => sq_nonneg _)
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hv μ)).trans (hv ν)
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hUpper

section Choi

variable {N : Type*} [Fintype N] [DecidableEq N]
variable [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]

omit [BorelSpace (Matrix.unitaryGroup N ℂ)] in
private theorem choi_twirl_entry (μ : Measure (Matrix.unitaryGroup N ℂ))
    (T : MatrixMap (N × N) (N × N) ℂ)
    (hT : ∀ M, T M = twoCopyTwirlMeasure μ M)
    (i j : (N × N) × (N × N)) :
    MatrixMap.choi_matrix T i j =
      ∫ v, twoCopyVector v i * star (twoCopyVector v j) ∂μ := by
  change T (Matrix.single i.2 j.2 1) i.1 j.1 = _
  rw [hT]
  unfold twoCopyTwirlMeasure
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  simp [twoCopyVector, Matrix.mul_apply, Matrix.single, ite_and]

omit [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] in
private theorem continuous_twirl_entry (i : (N × N) × (N × N)) :
    Continuous (fun v : Matrix.unitaryGroup N ℂ => twoCopyVector v i) := by
  simp only [twoCopyVector, Matrix.kroneckerMap_apply]
  have h (a b : N) : Continuous (fun v : Matrix.unitaryGroup N ℂ => (v : Matrix N N ℂ) a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  exact (h _ _).mul (h _ _)

private theorem choi_twirl_quadratic (μ : Measure (Matrix.unitaryGroup N ℂ))
    [IsProbabilityMeasure μ] (T : MatrixMap (N × N) (N × N) ℂ)
    (hT : ∀ M, T M = twoCopyTwirlMeasure μ M) (z : (N × N) × (N × N) → ℂ) :
    (star z ⬝ᵥ (MatrixMap.choi_matrix T *ᵥ z)).re =
      ∫ v, ‖∑ i, star (z i) * twoCopyVector v i‖ ^ 2 ∂μ := by
  let : CompactSpace (Matrix.unitaryGroup N ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  let a (i : (N × N) × (N × N)) (v : Matrix.unitaryGroup N ℂ) :=
    star (z i) * twoCopyVector v i
  let f (i j : (N × N) × (N × N)) (v : Matrix.unitaryGroup N ℂ) := a i v * star (a j v)
  have hF (i j) : Integrable (f i j) μ := by
    have ha (k) : Continuous (a k) := continuous_const.mul (continuous_twirl_entry k)
    exact ((ha i).mul (ha j).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hEntry (i j) : star (z i) * MatrixMap.choi_matrix T i j * z j =
      ∫ v, f i j v ∂μ := by
    rw [choi_twirl_entry μ T hT, ← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v
    simp only [f, a, star_mul, star_star]
    ring
  have hEq : (star z ⬝ᵥ (MatrixMap.choi_matrix T *ᵥ z)) =
      ∫ v, ∑ i, ∑ j, f i j v ∂μ := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, ← mul_assoc]
    simp_rw [hEntry]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hF i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hF i j)]
  rw [hEq]
  have hInt : Integrable (fun v => ∑ i, ∑ j, f i j v) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hF i j))
  change Complex.reCLM (∫ v, ∑ i, ∑ j, f i j v ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm hInt]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  have hSum : (∑ i, a i v) * star (∑ i, a i v) = ∑ i, ∑ j, f i j v := by
    simp only [f, star_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  change (∑ i, ∑ j, f i j v).re = ‖∑ i, a i v‖ ^ 2
  rw [← hSum, Complex.sq_norm]
  simpa only [Complex.star_def, Complex.ofReal_re] using
    congrArg Complex.re (Complex.mul_conj (∑ i, a i v))

private theorem choi_cp_gap (μ ν : Measure (Matrix.unitaryGroup N ℂ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T S : MatrixMap (N × N) (N × N) ℂ)
    (hT : ∀ M, T M = twoCopyTwirlMeasure μ M) (hS : ∀ M, S M = twoCopyTwirlMeasure ν M)
    (a b : ℝ) (hCP : ((b : ℂ) • S - (a : ℂ) • T).IsCompletelyPositive)
    (z : (N × N) × (N × N) → ℂ) :
    a * (∫ v, ‖∑ i, star (z i) * twoCopyVector v i‖ ^ 2 ∂μ) ≤
      b * (∫ v, ‖∑ i, star (z i) * twoCopyVector v i‖ ^ 2 ∂ν) := by
  have h := ((MatrixMap.choi_PSD_iff_CP_map _).mp hCP).dotProduct_mulVec_nonneg z
  change 0 ≤ star z ⬝ᵥ
    (MatrixMap.choi_equiv ((b : ℂ) • S - (a : ℂ) • T) *ᵥ z) at h
  simp only [map_sub, map_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul] at h
  have hReal := (Complex.nonneg_iff.mp h).1
  simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at hReal
  change 0 ≤ b * (star z ⬝ᵥ (MatrixMap.choi_matrix S *ᵥ z)).re -
    a * (star z ⬝ᵥ (MatrixMap.choi_matrix T *ᵥ z)).re at hReal
  rw [choi_twirl_quadratic ν S hS, choi_twirl_quadratic μ T hT] at hReal
  exact sub_nonneg.mp hReal

end Choi

private def qubit_shift_coefficient (H K : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ)
    (q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℂ :=
  let ((i, r), (j, s)) := q
  H j (1 - s) * (if r = s then (1 : ℂ) else -1) * K (1 - r) i -
    (c : ℂ) * (if q = ((0, 1), (0, 1)) then 1 else if q = ((0, 1), (1, 0)) then -1 else 0)

private theorem qubit_det_norm (v : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖(v : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := by
  let V : Matrix (Fin 2) (Fin 2) ℂ := v
  have hu : V.conjTranspose * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp v.property
  have hd : star V.det * V.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] using
      congrArg Matrix.det hu
  have hn := congrArg norm hd
  rw [norm_mul, norm_star, norm_one] at hn
  have hfactor : (‖V.det‖ - 1) * (‖V.det‖ + 1) = 0 := by nlinarith only [hn]
  rcases mul_eq_zero.mp hfactor with h | h
  · linarith
  · linarith [norm_nonneg V.det]

private theorem qubit_shift_lift (H K : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ)
    (v : Matrix.unitaryGroup (Fin 2) ℂ) :
    let V : Matrix (Fin 2) (Fin 2) ℂ := v
    (∑ q, qubit_shift_coefficient H K c q * twoCopyVector v q) =
      ((V * H * V.conjTranspose * K).trace - (c : ℂ)) * V.det := by
  intro V
  have hu : V.conjTranspose * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp v.property
  have hAdj : V.adjugate = V.det • V.conjTranspose := calc
    _ = V.conjTranspose * (V * V.adjugate) := by
      rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hPoly : (∑ q, qubit_shift_coefficient H K c q * twoCopyVector v q) =
      (V * H * V.adjugate * K).trace - (c : ℂ) * V.det := by
    simp [V, qubit_shift_coefficient, twoCopyVector, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace, Matrix.mul_apply,
      Matrix.det_fin_two, Matrix.adjugate_fin_two]
    ring
  rw [hPoly, hAdj, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Under (F2) of Appendix F, the centered variance of the actual
one-qubit learning gradient lies between the Haar variance times
`1 - ε` and the Haar variance times `1 + ε`. -/
theorem qubit_strong_design_gradient_variance
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ)]
    (ν : Measure (Matrix.unitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure ν]
    (T T₀ : MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hT : ∀ M, T M = twoCopyTwirlMeasure ν M)
    (hT₀ : ∀ M, T₀ M = twoCopyTwirlMeasure normalizedUnitaryHaar M)
    (ε : ℝ) (hLo : (T - ((1 - ε : ℝ) : ℂ) • T₀).IsCompletelyPositive)
    (hHi : (((1 + ε : ℝ) : ℂ) • T₀ - T).IsCompletelyPositive)
    (H G : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (Fin 2) ℂ) (θ : ℝ) (ψ : Fin 2 → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (Fin 2) (Fin 2) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (Fin 2) (Fin 2) ℂ)) i j) θ) :
    let g := fun v => deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ
    let var (μ : Measure (Matrix.unitaryGroup (Fin 2) ℂ)) :=
      (∫ v, (g v)^2 ∂μ) - (∫ v, g v ∂μ)^2
    (1 - ε) * var normalizedUnitaryHaar ≤ var ν ∧ var ν ≤ (1 + ε) * var normalizedUnitaryHaar := by
  intro g var
  let K := densityTangent G (pureDensity ((U θ : Matrix (Fin 2) (Fin 2) ℂ).mulVec ψ))
  let x (v : Matrix.unitaryGroup (Fin 2) ℂ) : ℂ :=
    ((v : Matrix (Fin 2) (Fin 2) ℂ) * H * (v : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * K).trace
  have hg_value (v) : g v = (x v).re :=
    (learning_cost_hasDerivAt H G hG U θ ψ hU v).deriv
  have hg_real (v) : (g v : ℂ) = x v := by
    rw [hg_value]
    exact generator_trace_response_is_real H G hH hG ((U θ : Matrix (Fin 2) (Fin 2) ℂ).mulVec ψ) v
  have hg_cont : Continuous g := by
    have hentry (i j : Fin 2) :
        Continuous (fun v : Matrix.unitaryGroup (Fin 2) ℂ => (v : Matrix (Fin 2) (Fin 2) ℂ) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    have hx : Continuous x := by
      simp only [x, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
      exact (continuous_finsetSum _ (fun k _ =>
        (continuous_finsetSum _ (fun l _ => (hentry i l).mul continuous_const)).mul
          (hentry j k).star)).mul continuous_const
    rw [funext hg_value]
    exact Complex.continuous_re.comp hx
  let : CompactSpace (Matrix.unitaryGroup (Fin 2) ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  refine centered_variance_order normalizedUnitaryHaar ν g hg_cont ε ?_
  intro c
  let z := fun q => star (qubit_shift_coefficient H K c q)
  have hLift (v : Matrix.unitaryGroup (Fin 2) ℂ) :
      ‖∑ i, star (z i) * twoCopyVector v i‖ ^ 2 = (g v - c)^2 := by
    simp only [z, star_star]
    rw [qubit_shift_lift]
    change ‖(x v - (c : ℂ)) * (v : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2 = _
    rw [← hg_real, ← Complex.ofReal_sub, norm_mul, qubit_det_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hL := choi_cp_gap normalizedUnitaryHaar ν T₀ T hT₀ hT (1 - ε) 1
    (by simpa only [Complex.ofReal_one, one_smul] using hLo) z
  have hUpp := choi_cp_gap ν normalizedUnitaryHaar T T₀ hT hT₀ 1 (1 + ε)
    (by simpa only [Complex.ofReal_one, one_smul] using hHi) z
  simp_rw [hLift, one_mul] at hL hUpp
  exact ⟨hL, hUpp⟩

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
