module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarSecondMoment
public import QuantumInfo.Channels.CPTP
import Mathlib.Analysis.Convex.Integral

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder Kronecker

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {α A : Type*} [TopologicalSpace α] [CompactSpace α]
variable [MeasurableSpace α] [BorelSpace α] [Fintype A]

noncomputable local instance : ContinuousENorm (Matrix A A ℂ) :=
  inferInstanceAs (ContinuousENorm (A → A → ℂ))

/-- The finite-dimensional average of weighted rank-one complex kernels. -/
noncomputable def weightedRankOneKernel (μ : Measure α) (w : α → ℝ) (x : α → A → ℂ) :
    Matrix A A ℂ :=
  ∫ a, w a • pureDensity (x a) ∂μ

private theorem rank_one_kernel_integrable (μ : Measure α) [IsProbabilityMeasure μ]
    (w : α → ℝ) (hw : Continuous w) (x : α → A → ℂ) (hx : ∀ i, Continuous (fun a => x a i)) :
    Integrable (fun a => (w a • pureDensity (x a) : A → A → ℂ)) μ := by
  let F : α → A → A → ℂ := fun a => w a • pureDensity (x a)
  have h : Continuous F := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun a => (w a : ℂ) * (x a i * star (x a j)))
    fun_prop
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Positivity of a weighted rank-one kernel whenever its density
is nonnegative. -/
theorem weighted_rank_one_kernel_psd (μ : Measure α) [IsProbabilityMeasure μ]
    (w : α → ℝ) (hw : Continuous w) (hpos : ∀ a, 0 ≤ w a)
    (x : α → A → ℂ) (hx : ∀ i, Continuous (fun a => x a i)) :
    (weightedRankOneKernel μ w x).PosSemidef := by
  have hc : Convex ℝ {M : Matrix A A ℂ | M.PosSemidef} := by
    intro M hM N hN a b ha hb _
    exact (hM.rsmul ha).add (hN.rsmul hb)
  exact hc.integral_mem Matrix.posSemidef_is_closed
    (Eventually.of_forall fun a => (Matrix.PosSemidef.outer_self_conj (x a)).rsmul (hpos a))
    (rank_one_kernel_integrable μ w hw x hx)

/-- A pointwise domination between densities gives the positive
semidefinite order of their averaged rank-one kernels. -/
theorem weighted_rank_one_kernel_sub_psd (μ : Measure α) [IsProbabilityMeasure μ]
    (w z : α → ℝ) (hw : Continuous w) (hz : Continuous z) (hle : ∀ a, w a ≤ z a)
    (x : α → A → ℂ) (hx : ∀ i, Continuous (fun a => x a i)) :
    (weightedRankOneKernel μ z x - weightedRankOneKernel μ w x).PosSemidef := by
  have h := weighted_rank_one_kernel_psd μ (fun a => z a - w a) (hz.sub hw)
    (fun a => sub_nonneg.mpr (hle a)) x hx
  unfold weightedRankOneKernel at *
  simp_rw [sub_smul] at h
  rw [integral_sub (rank_one_kernel_integrable μ z hz x hx)
    (rank_one_kernel_integrable μ w hw x hx)] at h
  exact h

section Unitary

variable {N : Type*} [Fintype N] [DecidableEq N]
variable [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]

/-- Vectorized entries of the two-copy unitary. -/
def twoCopyVector (v : Matrix.unitaryGroup N ℂ) :
    (N × N) × (N × N) → ℂ :=
  fun i => ((v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ)) i.1 i.2

omit [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)] in
private theorem continuous_two_copy_vector (i : (N × N) × (N × N)) :
    Continuous (fun v : Matrix.unitaryGroup N ℂ => twoCopyVector v i) := by
  simp only [twoCopyVector, Matrix.kroneckerMap_apply]
  have hEntry (k l : N) : Continuous (fun v : Matrix.unitaryGroup N ℂ => (v : Matrix N N ℂ) k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp continuous_subtype_val)
  exact (hEntry _ _).mul (hEntry _ _)

/-- The two-copy map obtained by averaging the Choi kernels of the
individual two-copy conjugations against a Haar density. -/
noncomputable def densityTwoCopyMap (f : Matrix.unitaryGroup N ℂ → ℝ) :
    MatrixMap (N × N) (N × N) ℂ :=
  (MatrixMap.choi_equiv).symm (weightedRankOneKernel normalizedUnitaryHaar f twoCopyVector)

/-- Pointwise ordering of two continuous Haar densities implies complete
positivity of the difference of their two-copy maps. -/
theorem density_two_copy_map_sub_cp (f h : Matrix.unitaryGroup N ℂ → ℝ)
    (hf : Continuous f) (hh : Continuous h) (hle : ∀ v, f v ≤ h v) :
    (densityTwoCopyMap h - densityTwoCopyMap f).IsCompletelyPositive := by
  let : CompactSpace (Matrix.unitaryGroup N ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  rw [MatrixMap.choi_PSD_iff_CP_map]
  change (MatrixMap.choi_equiv (densityTwoCopyMap h - densityTwoCopyMap f)).PosSemidef
  rw [map_sub]
  simp only [densityTwoCopyMap, LinearEquiv.apply_symm_apply]
  exact weighted_rank_one_kernel_sub_psd normalizedUnitaryHaar f h hf hh hle _
    continuous_two_copy_vector

private theorem constant_density_map (c : ℝ) :
    densityTwoCopyMap (N := N) (fun _ => c) =
      (c : ℂ) • densityTwoCopyMap (N := N) (fun _ => 1) := by
  unfold densityTwoCopyMap
  rw [← LinearEquiv.map_smul, weightedRankOneKernel, weightedRankOneKernel]
  simp only [one_smul, ← integral_smul]
  rfl

/-- The two inequalities in the source's (F2) hold for a continuous
density between 1 − ε and 1 + ε. -/
theorem bounded_density_has_strong_cp_order (f : Matrix.unitaryGroup N ℂ → ℝ)
    (hf : Continuous f) (ε : ℝ)
    (hLower : ∀ v, 1 - ε ≤ f v) (hUpper : ∀ v, f v ≤ 1 + ε) :
    (densityTwoCopyMap f - ((1 - ε : ℝ) : ℂ) • densityTwoCopyMap (fun _ => 1)).IsCompletelyPositive ∧
    (((1 + ε : ℝ) : ℂ) • densityTwoCopyMap (fun _ => 1) - densityTwoCopyMap f).IsCompletelyPositive := by
  rw [← constant_density_map (1 - ε), ← constant_density_map (1 + ε)]
  exact ⟨density_two_copy_map_sub_cp _ _ continuous_const hf hLower,
    density_two_copy_map_sub_cp _ _ hf continuous_const hUpper⟩

private theorem weighted_rank_one_entry (μ : Measure α) [IsProbabilityMeasure μ]
    (w : α → ℝ) (hw : Continuous w) (x : α → A → ℂ) (hx : ∀ i, Continuous (fun a => x a i))
    (i j : A) :
    weightedRankOneKernel μ w x i j = ∫ a, (w a : ℂ) * (x a i * star (x a j)) ∂μ := by
  let row : (A → A → ℂ) →L[ℝ] (A → ℂ) := ContinuousLinearMap.proj i
  let entry : (A → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  let e := entry.comp row
  change e (∫ a, (w a • pureDensity (x a) : A → A → ℂ) ∂μ) = _
  rw [← e.integral_comp_comm (rank_one_kernel_integrable μ w hw x hx)]
  rfl

/-- The Choi construction acts by the density-weighted integral of
two-copy conjugations, as in (F1). -/
theorem density_two_copy_map_apply (f : Matrix.unitaryGroup N ℂ → ℝ)
    (hf : Continuous f) (X : Matrix (N × N) (N × N) ℂ) (i j : N × N) :
    densityTwoCopyMap f X i j =
      ∫ v, (f v : ℂ) *
        (let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ);
         W * X * W.conjTranspose) i j ∂normalizedUnitaryHaar := by
  let : CompactSpace (Matrix.unitaryGroup N ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  let a (s t : N × N) (v : Matrix.unitaryGroup N ℂ) :=
    (f v : ℂ) * (twoCopyVector v (i,s) * star (twoCopyVector v (j,t)))
  have ha (s t) : Integrable (a s t) normalizedUnitaryHaar := by
    have h : Continuous (a s t) := by
      dsimp only [a]
      exact (Complex.continuous_ofReal.comp hf).mul
        ((continuous_two_copy_vector (i,s)).mul (Continuous.star (continuous_two_copy_vector (j,t))))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∑ s, ∑ t, X s t * weightedRankOneKernel normalizedUnitaryHaar f twoCopyVector (i,s) (j,t)) = _
  simp_rw [weighted_rank_one_entry normalizedUnitaryHaar f hf twoCopyVector continuous_two_copy_vector]
  have hWeighted (s t) : Integrable (fun v => X s t * a s t v) normalizedUnitaryHaar :=
    (ha s t).const_mul _
  have hpoint (v : Matrix.unitaryGroup N ℂ) :
      (f v : ℂ) * (let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ);
        W * X * W.conjTranspose) i j = ∑ s, ∑ t, X s t * a s t v := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
      a, twoCopyVector]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp_rw [hpoint, integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun t _ => hWeighted s t),
    integral_finsetSum _ (fun t _ => hWeighted _ t), integral_const_mul]
  rfl

/-- A continuous nonnegative Haar density represents its actual two-copy
twirl channel under the weighted probability measure of (F1). -/
theorem density_two_copy_map_eq_weighted_twirl (f : Matrix.unitaryGroup N ℂ → ℝ)
    (hf : Continuous f) (hpos : ∀ v, 0 ≤ f v) (X : Matrix (N × N) (N × N) ℂ) :
    densityTwoCopyMap f X =
      twoCopyTwirlMeasure (normalizedUnitaryHaar.withDensity fun v => ENNReal.ofReal (f v)) X := by
  ext i j
  rw [density_two_copy_map_apply f hf]
  change _ = ∫ v : Matrix.unitaryGroup N ℂ,
    (let W := (v : Matrix N N ℂ) ⊗ₖ (v : Matrix N N ℂ);
      W * X * W.conjTranspose) i j
    ∂(normalizedUnitaryHaar.withDensity fun v => ENNReal.ofReal (f v))
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal, hpos, Complex.real_smul]

end Unitary

/-- A bounded perturbation can change the mean of a centered response.
Its new mean is the tilt parameter times the old second moment. -/
theorem tilted_mean_from_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (g : α → ℝ) (hg : Measurable g)
    (hi : Integrable g μ) (hii : Integrable (fun x => g x ^ 2) μ)
    (hzero : (∫ x, g x ∂μ) = 0) (s : ℝ) (hpos : ∀ x, 0 ≤ 1 + s * g x) :
    let ν := μ.withDensity (fun x => ENNReal.ofReal (1 + s * g x))
    IsProbabilityMeasure ν ∧ (∫ x, g x ∂ν) = s * ∫ x, g x ^ 2 ∂μ := by
  intro ν
  have hmass : (∫ x, 1 + s * g x ∂μ) = 1 := by
    rw [integral_add (integrable_const _) (hi.const_mul s), integral_const,
      integral_const_mul, hzero]
    simp
  constructor
  · constructor
    change μ.withDensity (fun x => ENNReal.ofReal (1 + s * g x)) Set.univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun x => 1 + s * g x)
        ((integrable_const _).add (hi.const_mul s))
        (Eventually.of_forall hpos), hmass, ENNReal.ofReal_one]
  · change (∫ x, g x ∂(μ.withDensity (fun x => ENNReal.ofReal (1 + s * g x)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal, hpos, smul_eq_mul]
    have heq (x : α) : (1 + s * g x) * g x = g x + s * g x ^ 2 := by ring
    simp_rw [heq]
    rw [integral_add hi (hii.const_mul s), integral_const_mul, hzero, zero_add]

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
