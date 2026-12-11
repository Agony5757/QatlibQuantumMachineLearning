module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarSecondMoment
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.ReducedTangent

/-! The rescaled gradient covariance with a target on S and an ansatz on S × D. -/

@[expose] public section

set_option autoImplicit false

open scoped Matrix Kronecker
open MeasureTheory WithLp

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]

/-- Lift a target unitary by the identity on the dilation space. -/
def dilatedTargetUnitary (v : Matrix.unitaryGroup S ℂ) : Matrix.unitaryGroup (S × D) ℂ :=
  ⟨(v : Matrix S S ℂ) ⊗ₖ (1 : Matrix D D ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp v.property, Matrix.one_kronecker_one]⟩

/-- One summand in Eq. (C12). The target rotates only S and the
unitary ansatz may act jointly on S and the dilation D. -/
def dilatedLearningCost (H : Matrix S S ℂ) (ψ : S × D → ℂ)
    (u : Matrix.unitaryGroup (S × D) ℂ) (v : Matrix.unitaryGroup S ℂ) : ℝ :=
  learningCost (H ⊗ₖ (1 : Matrix D D ℂ)) (pureDensity ψ) u (dilatedTargetUnitary v)

private theorem reduce_derivative_trace (H : Matrix S S ℂ)
    (v : Matrix.unitaryGroup S ℂ) (T : Matrix (S × D) (S × D) ℂ) :
    (((dilatedTargetUnitary (D := D) v : Matrix.unitaryGroup (S × D) ℂ) : Matrix (S × D) (S × D) ℂ) *
      (H ⊗ₖ (1 : Matrix D D ℂ)) * ((dilatedTargetUnitary v : Matrix.unitaryGroup (S × D) ℂ) :
        Matrix (S × D) (S × D) ℂ).conjTranspose * T).trace =
    ((v : Matrix S S ℂ) * H * (v : Matrix S S ℂ).conjTranspose * T.traceRight).trace := by
  simp only [dilatedTargetUnitary, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [Matrix.trace_mul_comm _ T, Matrix.trace_mul_kron_one_right, Matrix.trace_mul_comm]

/-- The actual derivative of a dilated summand is the normalized-system
observable contracted against the reduced state tangent. -/
theorem dilated_learning_cost_hasDerivAt (H : Matrix S S ℂ)
    (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ : S × D → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ)
    (v : Matrix.unitaryGroup S ℂ) :
    HasDerivAt (fun t => dilatedLearningCost H ψ (U t) v)
      (((v : Matrix S S ℂ) * H * (v : Matrix S S ℂ).conjTranspose *
        (densityTangent G (pureDensity ((U θ : Matrix (S × D) (S × D) ℂ).mulVec ψ))).traceRight).trace.re) θ := by
  have h := learning_cost_hasDerivAt (H ⊗ₖ (1 : Matrix D D ℂ)) G hG U θ ψ hU (dilatedTargetUnitary v)
  rw [reduce_derivative_trace] at h
  simpa only [dilatedLearningCost] using h

private theorem dilated_gradient_complex (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ : S × D → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ)
    (v : Matrix.unitaryGroup S ℂ) :
    Complex.ofReal (deriv (fun t => dilatedLearningCost H ψ (U t) v) θ) =
      ((v : Matrix S S ℂ) * H * (v : Matrix S S ℂ).conjTranspose *
        (densityTangent G (pureDensity ((U θ : Matrix (S × D) (S × D) ℂ).mulVec ψ))).traceRight).trace := by
  have hermitian : (H ⊗ₖ (1 : Matrix D D ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_kronecker, hH.eq, Matrix.conjTranspose_one]
  have hreal := generator_trace_response_is_real _ G hermitian hG
    ((U θ : Matrix (S × D) (S × D) ℂ).mulVec ψ) (dilatedTargetUnitary v)
  rw [reduce_derivative_trace] at hreal
  rw [(dilated_learning_cost_hasDerivAt H G hG U θ ψ hU v).deriv]
  exact hreal

/-- The actual crossed gradient moment for two dilated summands under
any target distribution with the raw second Haar moment. -/
theorem measure_dilated_gradient_cross [MeasurableSpace (Matrix.unitaryGroup S ℂ)]
    [BorelSpace (Matrix.unitaryGroup S ℂ)] (μ : Measure (Matrix.unitaryGroup S ℂ))
    (hMoment : MatchesSecondMomentMeasure μ)
    (H K : Matrix S S ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ ξ : S × D → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ) :
    let B := (densityTangent G (pureDensity ((U θ : Matrix (S × D) (S × D) ℂ).mulVec ψ))).traceRight
    let C := (densityTangent G (pureDensity ((U θ : Matrix (S × D) (S × D) ℂ).mulVec ξ))).traceRight
    (∫ v : Matrix.unitaryGroup S ℂ,
      Complex.ofReal (deriv (fun t => dilatedLearningCost H ψ (U t) v) θ) *
      Complex.ofReal (deriv (fun t => dilatedLearningCost K ξ (U t) v) θ)
      ∂μ) =
      (((H * K).trace - H.trace * K.trace / Fintype.card S) /
        ((Fintype.card S : ℂ)^2 - 1)) * (B * C).trace := by
  intro B C
  simp_rw [dilated_gradient_complex H hH G hG U θ ψ hU, dilated_gradient_complex K hK G hG U θ ξ hU]
  apply integral_traceless_cross_moment hMoment
  rw [Matrix.traceRight_trace, trace_tangent_zero]

/-- Haar's crossed moment for two actual derivatives in Eq. (C12).
The contracted state tangents are reduced over the dilation before pairing. -/
theorem haar_dilated_gradient_cross [MeasurableSpace (Matrix.unitaryGroup S ℂ)]
    [BorelSpace (Matrix.unitaryGroup S ℂ)] (hDim : 1 < Fintype.card S)
    (H K : Matrix S S ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ ξ : S × D → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ) :
    let B := (densityTangent G (pureDensity ((U θ : Matrix (S × D) (S × D) ℂ).mulVec ψ))).traceRight
    let C := (densityTangent G (pureDensity ((U θ : Matrix (S × D) (S × D) ℂ).mulVec ξ))).traceRight
    (∫ v : Matrix.unitaryGroup S ℂ,
      Complex.ofReal (deriv (fun t => dilatedLearningCost H ψ (U t) v) θ) *
      Complex.ofReal (deriv (fun t => dilatedLearningCost K ξ (U t) v) θ)
      ∂normalizedUnitaryHaar) =
      (((H * K).trace - H.trace * K.trace / Fintype.card S) /
        ((Fintype.card S : ℂ)^2 - 1)) * (B * C).trace :=
  measure_dilated_gradient_cross normalizedUnitaryHaar (normalized_haar_matches_second_moment hDim) H K hH hK G hG U θ ψ ξ hU

private theorem normalized_evolved_vector (U : Matrix.unitaryGroup (S × D) ℂ)
    (ψ : S × D → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ‖toLp 2 ((U : Matrix (S × D) (S × D) ℂ).mulVec ψ)‖ = 1 := by
  let χ := (U : Matrix (S × D) (S × D) ℂ).mulVec ψ
  let x : EuclideanSpace ℂ (S × D) := toLp 2 χ
  have hU : (U : Matrix (S × D) (S × D) ℂ).conjTranspose * (U : Matrix _ _ ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  have hχ : star χ ⬝ᵥ χ = 1 := by
    dsimp only [χ]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
      Matrix.vecMul_one, hψ]
  have hsquare : ‖x‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct]
    change (χ ⬝ᵥ star χ).re = 1
    rw [dotProduct_comm, hχ, Complex.one_re]
  exact by nlinarith [norm_nonneg x]

/-- The dimension-independent generator bound for a crossed gradient
moment under any distribution with the raw second Haar moment. -/
theorem measure_dilated_gradient_cross_norm_le [MeasurableSpace (Matrix.unitaryGroup S ℂ)]
    [BorelSpace (Matrix.unitaryGroup S ℂ)] (μ : Measure (Matrix.unitaryGroup S ℂ))
    (hMoment : MatchesSecondMomentMeasure μ)
    (H K : Matrix S S ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ ξ : S × D → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hξ : star ξ ⬝ᵥ ξ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ) :
    ‖∫ v : Matrix.unitaryGroup S ℂ,
      Complex.ofReal (deriv (fun t => dilatedLearningCost H ψ (U t) v) θ) *
      Complex.ofReal (deriv (fun t => dilatedLearningCost K ξ (U t) v) θ)
      ∂μ‖ ≤
      ‖((H * K).trace - H.trace * K.trace / Fintype.card S) /
        ((Fintype.card S : ℂ)^2 - 1)‖ *
        (4 * ‖Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G‖ ^ 2) := by
  rw [measure_dilated_gradient_cross μ hMoment H K hH hK G hG U θ ψ ξ hU, norm_mul]
  exact mul_le_mul_of_nonneg_left (reduced_tangent_product_trace_norm_le G hG _ _
    (normalized_evolved_vector (U θ) ψ hψ) (normalized_evolved_vector (U θ) ξ hξ)) (norm_nonneg _)

/-- The covariance bound for two actual dilated gradient terms has a
generator factor independent of the dilation dimension. -/
theorem haar_dilated_gradient_cross_norm_le [MeasurableSpace (Matrix.unitaryGroup S ℂ)]
    [BorelSpace (Matrix.unitaryGroup S ℂ)] (hDim : 1 < Fintype.card S)
    (H K : Matrix S S ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ ξ : S × D → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hξ : star ξ ⬝ᵥ ξ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ) :
    ‖∫ v : Matrix.unitaryGroup S ℂ,
      Complex.ofReal (deriv (fun t => dilatedLearningCost H ψ (U t) v) θ) *
      Complex.ofReal (deriv (fun t => dilatedLearningCost K ξ (U t) v) θ)
      ∂normalizedUnitaryHaar‖ ≤
      ‖((H * K).trace - H.trace * K.trace / Fintype.card S) /
        ((Fintype.card S : ℂ)^2 - 1)‖ *
        (4 * ‖Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G‖ ^ 2) :=
  measure_dilated_gradient_cross_norm_le normalizedUnitaryHaar (normalized_haar_matches_second_moment hDim) H K hH hK G hG U θ ψ ξ hψ hξ hU

open scoped BigOperators in
/-- Equation (C12) after expanding the fixed reference measurement into
a finite ensemble. The coefficients include both training and reference weights. -/
def dilatedEnsembleCost {I : Type*} [Fintype I] (q : I → ℝ) (H : I → Matrix S S ℂ)
    (ψ : I → S × D → ℂ) (u : Matrix.unitaryGroup (S × D) ℂ)
    (v : Matrix.unitaryGroup S ℂ) : ℝ :=
  ∑ i, q i * dilatedLearningCost (H i) (ψ i) u v

open scoped BigOperators in
/-- Bound the gradient variance of a finite expanded ensemble under a
finite target measure matching the raw Haar second moment. -/
theorem measure_dilated_ensemble_variance_le {I : Type*} [Fintype I]
    [MeasurableSpace (Matrix.unitaryGroup S ℂ)] [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (μ : Measure (Matrix.unitaryGroup S ℂ))
    [IsFiniteMeasure μ] (hMoment : MatchesSecondMomentMeasure μ) (q : I → ℝ) (H : I → Matrix S S ℂ)
    (hH : ∀ i, (H i).IsHermitian) (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ : I → S × D → ℂ)
    (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ)
    (M : ℝ) (hM : ∀ i j,
      ‖(((H i * H j).trace - (H i).trace * (H j).trace / Fintype.card S) /
        ((Fintype.card S : ℂ)^2 - 1))‖ ≤ M) :
    let g := fun v => deriv (fun t => dilatedEnsembleCost q H ψ (U t) v) θ
    (∫ v, g v ^ 2 ∂μ) - (∫ v, g v ∂μ)^2 ≤
      (∑ i, |q i|) ^ 2 * (M * (4 * ‖Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G‖ ^ 2)) := by
  intro g
  let a (i : I) (v : Matrix.unitaryGroup S ℂ) :=
    deriv (fun t => dilatedLearningCost (H i) (ψ i) (U t) v) θ
  let b (i : I) (v : Matrix.unitaryGroup S ℂ) := Complex.ofReal (a i v)
  let B (i : I) := (densityTangent G
    (pureDensity ((U θ : Matrix (S × D) (S × D) ℂ).mulVec (ψ i)))).traceRight
  let K := 4 * ‖Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G‖ ^ 2
  have hg (v) : g v = ∑ i, q i * a i v := by
    have h (i : I) := (dilated_learning_cost_hasDerivAt (H i) G hG U θ (ψ i) hU v)
    have h₁ (i : I) : HasDerivAt (fun t => q i * dilatedLearningCost (H i) (ψ i) (U t) v)
        (q i * a i v) θ := by
      dsimp only [a]
      rw [(h i).deriv]
      exact (h i).const_mul (q i)
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h₁ i)).deriv
  have hb (i : I) (v : Matrix.unitaryGroup S ℂ) :
      b i v = ((v : Matrix S S ℂ) * H i * (v : Matrix S S ℂ).conjTranspose * B i).trace :=
    dilated_gradient_complex (H i) (hH i) G hG U θ (ψ i) hU v
  let : CompactSpace (Matrix.unitaryGroup S ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hc (i : I) : Continuous (b i) := by
    simp_rw [show b i = _ from funext (hb i)]
    fun_prop
  have hint (i j : I) : Integrable (fun v => b i v * b j v) μ :=
    ((hc i).mul (hc j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hscaled (i j : I) : Integrable (fun v => ((q i : ℂ) * q j) * (b i v * b j v)) μ :=
    (hint i j).const_mul _
  have hExpand (v) : Complex.ofReal (g v ^ 2) =
      ∑ i, ∑ j, ((q i : ℂ) * q j) * (b i v * b j v) := by
    rw [hg]
    simp only [pow_two, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul_sum, b]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hInt : Integrable (fun v => Complex.ofReal (g v ^ 2)) μ := by
    simp_rw [hExpand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hscaled i j
  have hIntegral : (∫ v, g v ^ 2 ∂μ) =
      (∑ i, ∑ j, ((q i : ℂ) * q j) * (∫ v, b i v * b j v ∂μ)).re := by
    change (∫ v, Complex.reCLM (Complex.ofReal (g v ^ 2)) ∂μ) = _
    rw [Complex.reCLM.integral_comp_comm hInt]
    simp_rw [hExpand, integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ fun j _ => hscaled i j),
      integral_finsetSum _ (fun j _ => hscaled _ j), integral_const_mul]
    rfl
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  rw [hIntegral]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ i, ∑ j, (|q i| * |q j|) * (M * K) := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (measure_dilated_gradient_cross_norm_le μ hMoment (H i) (H j) (hH i) (hH j)
        G hG U θ (ψ i) (ψ j) (hψ i) (hψ j) hU).trans
          (mul_le_mul_of_nonneg_right (hM i j) (by positivity))
    _ = _ := by
      simp only [K, ← Finset.sum_mul, pow_two, Finset.sum_mul_sum]

open scoped BigOperators in
/-- The variance of the actual finite-ensemble gradient is bounded by
the largest centered Haar observable coefficient times the squared total
absolute training weight and four times the squared generator norm. -/
theorem haar_dilated_ensemble_variance_le {I : Type*} [Fintype I]
    [MeasurableSpace (Matrix.unitaryGroup S ℂ)] [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (hDim : 1 < Fintype.card S) (q : I → ℝ) (H : I → Matrix S S ℂ)
    (hH : ∀ i, (H i).IsHermitian) (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ : I → S × D → ℂ)
    (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ)
    (M : ℝ) (hM : ∀ i j,
      ‖(((H i * H j).trace - (H i).trace * (H j).trace / Fintype.card S) /
        ((Fintype.card S : ℂ)^2 - 1))‖ ≤ M) :
    let g := fun v => deriv (fun t => dilatedEnsembleCost q H ψ (U t) v) θ
    (∫ v, g v ^ 2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 ≤
      (∑ i, |q i|) ^ 2 * (M * (4 * ‖Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G‖ ^ 2)) :=
  measure_dilated_ensemble_variance_le normalizedUnitaryHaar (normalized_haar_matches_second_moment hDim) q H hH G hG U θ ψ hψ hU M hM

omit [DecidableEq S] in
private theorem centered_haar_coeff_le (H K : Matrix S S ℂ)
    (hd : 1 < Fintype.card S) (A T : ℝ) (hT : 0 ≤ T)
    (hH : ‖H.trace‖ ≤ A * Fintype.card S) (hK : ‖K.trace‖ ≤ A * Fintype.card S)
    (hHK : ‖(H * K).trace‖ ≤ T * Fintype.card S) :
    ‖((H * K).trace - H.trace * K.trace / Fintype.card S) /
      ((Fintype.card S : ℂ)^2 - 1)‖ ≤ (2 * (T + A^2)) / Fintype.card S := by
  let d := (Fintype.card S : ℝ)
  have h₂ : 2 ≤ d := by
    dsimp only [d]
    exact_mod_cast (show 2 ≤ Fintype.card S from hd)
  have hd₀ : 0 < d := by linarith
  have hd₁ : 0 < d^2 - 1 := by nlinarith
  have hden : ‖(Fintype.card S : ℂ)^2 - 1‖ = d^2 - 1 := by
    rw [show (Fintype.card S : ℂ)^2 - 1 = Complex.ofReal (d^2 - 1) by
      simp [d, Complex.ofReal_sub, Complex.ofReal_pow], Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hd₁.le]
  rw [norm_div, hden]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) hd₁.le).trans ?_
  rw [norm_div, norm_mul, Complex.norm_natCast]
  change (‖(H * K).trace‖ + ‖H.trace‖ * ‖K.trace‖ / d) / (d^2 - 1) ≤
    (2 * (T + A^2)) / d
  have hAA : 0 ≤ A*d := (norm_nonneg _).trans hH
  have hProd : ‖H.trace‖ * ‖K.trace‖ / d ≤ A^2*d := by
    apply (div_le_iff₀ hd₀).2
    calc
      _ ≤ (A*d)*(A*d) := mul_le_mul hH hK (norm_nonneg _) hAA
      _ = _ := by ring
  have hR : d / (d^2 - 1) ≤ 2 / d := (div_le_div_iff₀ hd₁ hd₀).2 (by nlinarith)
  calc
    _ ≤ ((T+A^2)*d) / (d^2 - 1) :=
      div_le_div_of_nonneg_right (by linarith only [hHK, hProd]) hd₁.le
    _ = (T+A^2) * (d / (d^2 - 1)) := by rw [mul_div_assoc]
    _ ≤ (T+A^2) * (2/d) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

open scoped BigOperators in
/-- The gradient variance of the finite expanded ensemble is O(1/d)
for a finite target distribution matching the raw second Haar moment. -/
theorem measure_dilated_ensemble_variance_dim_le {I : Type*} [Fintype I]
    [MeasurableSpace (Matrix.unitaryGroup S ℂ)] [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (μ : Measure (Matrix.unitaryGroup S ℂ))
    [IsFiniteMeasure μ] (hMoment : MatchesSecondMomentMeasure μ) (q : I → ℝ) (H : I → Matrix S S ℂ)
    (hH : ∀ i, (H i).IsHermitian) (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ : I → S × D → ℂ)
    (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ)
    (A T W L : ℝ) (hT : 0 ≤ T)
    (hTrace : ∀ i, ‖(H i).trace‖ ≤ A * Fintype.card S)
    (hPair : ∀ i j, ‖(H i * H j).trace‖ ≤ T * Fintype.card S)
    (hWeight : ∑ i, |q i| ≤ W)
    (hGenerator : ‖Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G‖ ^ 2 ≤ L) :
    let g := fun v => deriv (fun t => dilatedEnsembleCost q H ψ (U t) v) θ
    (∫ v, g v ^ 2 ∂μ) - (∫ v, g v ∂μ)^2 ≤
      (8 * W^2 * (T + A^2) * L) / Fintype.card S := by
  intro g
  refine (measure_dilated_ensemble_variance_le μ hMoment q H hH G hG U θ ψ hψ hU _
    fun i j => centered_haar_coeff_le (H i) (H j) hMoment.1 A T hT (hTrace i) (hTrace j)
      (hPair i j)).trans ?_
  calc
    _ ≤ W^2 * ((2 * (T+A^2) / Fintype.card S) * (4 * L)) := by
      gcongr
    _ = _ := by ring

open scoped BigOperators in
/-- The normalized-Haar gradient variance of the finite ensemble in
Eq. (C12) is bounded by an explicit constant divided by the system
dimension under the trace, weight, and generator budgets of Theorem 5. -/
theorem haar_dilated_ensemble_variance_dim_le {I : Type*} [Fintype I]
    [MeasurableSpace (Matrix.unitaryGroup S ℂ)] [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (hDim : 1 < Fintype.card S) (q : I → ℝ) (H : I → Matrix S S ℂ)
    (hH : ∀ i, (H i).IsHermitian) (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ : I → S × D → ℂ)
    (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ)
    (A T W L : ℝ) (hT : 0 ≤ T)
    (hTrace : ∀ i, ‖(H i).trace‖ ≤ A * Fintype.card S)
    (hPair : ∀ i j, ‖(H i * H j).trace‖ ≤ T * Fintype.card S)
    (hWeight : ∑ i, |q i| ≤ W)
    (hGenerator : ‖Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G‖ ^ 2 ≤ L) :
    let g := fun v => deriv (fun t => dilatedEnsembleCost q H ψ (U t) v) θ
    (∫ v, g v ^ 2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 ≤
      (8 * W^2 * (T + A^2) * L) / Fintype.card S :=
  measure_dilated_ensemble_variance_dim_le normalizedUnitaryHaar (normalized_haar_matches_second_moment hDim) q H hH G hG U θ ψ hψ hU A T W L hT
    hTrace hPair hWeight hGenerator

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
