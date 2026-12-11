module
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.WalshChoiOrder
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Probability.Moments.Variance

/-! A smoothed and complemented Walsh law refutes the upper variance comparison. -/

public section

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.Elementwise ENNReal Kronecker ComplexOrder
open QatlibQuantumMachineLearning.Papers.ScramblerGrad

set_option autoImplicit false

private abbrev Target := Matrix.unitaryGroup (Fin 4) ℂ

private noncomputable def grad (v : Target) : ℝ :=
  deriv (fun t => twoQubitFlatCost t v) 0

private theorem grad_continuous : Continuous grad := by
  unfold grad
  simp_rw [two_qubit_flat_gradient]
  have h (i j : Fin 4) : Continuous (fun v : Target => (v : Matrix (Fin 4) (Fin 4) ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact ((h 0 0).norm.pow 2).sub ((h 1 0).norm.pow 2)

private theorem exists_low_gradient_neighborhood :
    ∃ O : Set Target, IsOpen O ∧ (1 : Target) ∈ O ∧
      ∀ x ∈ O, ∀ ω : WalshSample, (grad (x * walshTarget ω))^2 ≤ 1 / 40 := by
  let O := ⋂ ω : WalshSample, {x : Target | (grad (x * walshTarget ω))^2 < 1 / 40}
  refine ⟨O, ?_, ?_, ?_⟩
  · apply isOpen_iInter_of_finite
    intro ω
    exact isOpen_Iio.preimage ((grad_continuous.comp (continuous_mul_const _)).pow 2)
  · refine Set.mem_iInter.mpr fun ω => ?_
    simp only [Set.mem_ofPred_eq, one_mul, grad, two_qubit_flat_gradient, walsh_target_norm]
    norm_num
  · intro x hx ω
    exact le_of_lt (Set.mem_iInter.mp hx ω)

private theorem normalized_haar_preserving_right [MeasurableSpace Target] [BorelSpace Target]
    (v : Target) :
    Measure.map (fun u : Target => u * v) normalizedUnitaryHaar = normalizedUnitaryHaar := by
  let : CompactSpace Target := isCompact_iff_compactSpace.mp complex_unitary_isCompact
  let H : Measure Target := normalizedUnitaryHaar
  let Ht := Measure.map (fun u : Target => u * v) H
  let : Measure.IsHaarMeasure H := by
    unfold H normalizedUnitaryHaar
    infer_instance
  let : Measure.IsMulLeftInvariant Ht := isMulLeftInvariant_map_mul_right v
  let : IsProbabilityMeasure Ht := by
    constructor
    change Measure.map (fun u : Target => u * v) H Set.univ = 1
    rw [Measure.map_apply (measurable_mul_const v) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace Ht H
  have hMass := congrArg (fun μ : Measure Target => μ Set.univ) h
  simp only [measure_univ, Measure.smul_apply] at hMass
  change (1 : ℝ≥0∞) = Measure.haarScalarFactor Ht H * 1 at hMass
  rw [mul_one] at hMass
  change Ht = H
  have hc : Measure.haarScalarFactor Ht H = (1 : NNReal) := by exact_mod_cast hMass.symm
  rw [h, hc, one_smul]

private noncomputable def meanMeasure {S X : Type*} [Fintype S] [MeasurableSpace X]
    (μ : S → Measure X) : Measure X :=
  (Fintype.card S : ℝ≥0∞)⁻¹ • ∑ s : S, μ s

private theorem mean_measure_apply {S X : Type*} [Fintype S] [MeasurableSpace X]
    (μ : S → Measure X) (A : Set X) :
    meanMeasure μ A = (Fintype.card S : ℝ≥0∞)⁻¹ * ∑ s : S, μ s A := by
  simp only [meanMeasure, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]

private theorem mean_measure_le {S X : Type*} [Fintype S] [Nonempty S] [MeasurableSpace X]
    (μ : S → Measure X) (ν : Measure X) (h : ∀ s, μ s ≤ ν) :
    meanMeasure μ ≤ ν := by
  refine Measure.le_iff.mpr fun A _ => ?_
  rw [mean_measure_apply μ A]
  have hSum : (∑ s : S, μ s A) ≤ ∑ _s : S, ν A :=
    Finset.sum_le_sum (fun s _ => h s A)
  have hCard : (Fintype.card S : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card S : ℝ≥0∞)⁻¹ * ∑ _s : S, ν A := mul_le_mul_of_nonneg_left hSum zero_le
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc,
        ENNReal.inv_mul_cancel hCard (ENNReal.natCast_ne_top _), one_mul]

private noncomputable def smoothedWalsh [MeasurableSpace Target] (η : Measure Target) :
    Measure Target :=
  meanMeasure fun ω : WalshSample => Measure.map (fun x : Target => x * walshTarget ω) η

private theorem smoothed_walsh_le [MeasurableSpace Target] [BorelSpace Target]
    (η : Measure Target) (c : ℝ≥0∞) (hη : η ≤ c • normalizedUnitaryHaar) :
    smoothedWalsh η ≤ c • normalizedUnitaryHaar := by
  apply mean_measure_le
  intro ω
  calc
    _ ≤ Measure.map (fun x : Target => x * walshTarget ω) (c • normalizedUnitaryHaar) :=
      Measure.map_mono hη (measurable_mul_const _)
    _ = _ := by rw [Measure.map_smul c (measurable_mul_const _).aemeasurable, normalized_haar_preserving_right]

private theorem affine_residual_strict_bound (t a b : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1 / 2) (hb : a^2 ≤ b) (hb' : b ≤ 1 / 40) :
    (1 + t * (3 / 8)) * (1 / 10) < (1 + t) * (1 / 10) - t * b - (-t * a)^2 := by
  have hta : t * a^2 ≤ (1 / 2 : ℝ) * (1 / 40) :=
    mul_le_mul ht' (hb.trans hb') (sq_nonneg _) (by norm_num)
  have hpos : 0 < t * ((1 / 16 : ℝ) - b - t * a^2) :=
    mul_pos ht (by linarith)
  nlinarith only [hpos]

private theorem mean_measure_probability {S X : Type*} [Fintype S] [Nonempty S] [MeasurableSpace X]
    (μ : S → Measure X) (hμ : ∀ s, IsProbabilityMeasure (μ s)) :
    IsProbabilityMeasure (meanMeasure μ) := by
  constructor
  have h (s : S) : μ s Set.univ = 1 := (hμ s).measure_univ
  simp only [mean_measure_apply, h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Fintype.card_ne_zero (α := S))) (ENNReal.natCast_ne_top _)

private theorem mean_measure_integral {S X E : Type*} [Fintype S] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : S → Measure X) (f : X → E) (hf : ∀ s, Integrable f (μ s)) :
    (∫ x, f x ∂meanMeasure μ) =
      (Fintype.card S : ℝ)⁻¹ • ∑ s : S, ∫ x, f x ∂μ s := by
  rw [meanMeasure, integral_smul_measure, integral_finsetSum_measure (fun s _ => hf s)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]

private theorem smoothed_walsh_probability [MeasurableSpace Target] [BorelSpace Target]
    (η : Measure Target) [IsProbabilityMeasure η] : IsProbabilityMeasure (smoothedWalsh η) := by
  apply mean_measure_probability
  intro ω
  constructor
  rw [Measure.map_apply (measurable_mul_const (walshTarget ω)) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

private theorem probability_restricted_haar [MeasurableSpace Target] [BorelSpace Target]
    (O : Set Target) (hO : IsOpen O) (ho : (1 : Target) ∈ O) :
    let H : Measure Target := normalizedUnitaryHaar
    IsProbabilityMeasure ((H O)⁻¹ • H.restrict O) := by
  let H : Measure Target := normalizedUnitaryHaar
  let : Measure.IsHaarMeasure H := by
    unfold H normalizedUnitaryHaar
    infer_instance
  have hne : H O ≠ 0 := (hO.measure_pos H ⟨1, ho⟩).ne'
  have hfin : H O ≠ ∞ := measure_ne_top H O
  constructor
  change ((H O)⁻¹ • H.restrict O) Set.univ = 1
  rw [Measure.smul_apply, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hne hfin

private theorem smoothed_walsh_second_small [MeasurableSpace Target] [BorelSpace Target]
    (η : Measure Target) [IsProbabilityMeasure η]
    (hη : ∀ ω : WalshSample, ∀ᵐ x ∂η, (grad (x * walshTarget ω))^2 ≤ 1 / 40) :
    (∫ v, (grad v)^2 ∂smoothedWalsh η) ≤ 1 / 40 := by
  let u := fun ω : WalshSample => fun x : Target => x * walshTarget ω
  let μ := fun ω => η.map (u ω)
  let f := fun v => (grad v)^2
  let : CompactSpace Target := isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hf : Continuous f := grad_continuous.pow 2
  have hM (ω : WalshSample) : Measurable (u ω) := measurable_mul_const _
  have hμ (ω : WalshSample) : IsProbabilityMeasure (μ ω) := by
    constructor
    rw [Measure.map_apply (hM ω) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hi (ω : WalshSample) : Integrable f (μ ω) := by
    have := hμ ω
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (ω : WalshSample) : (∫ v, f v ∂μ ω) ≤ 1 / 40 := by
    rw [integral_map (hM ω).aemeasurable (hf.aestronglyMeasurable)]
    have hcomp : Integrable (fun x => f (u ω x)) η :=
      (hf.comp (continuous_mul_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simpa using integral_mono_ae hcomp (integrable_const (1 / 40 : ℝ)) (hη ω)
  change (∫ v, f v ∂meanMeasure μ) ≤ _
  rw [mean_measure_integral μ f hi, smul_eq_mul]
  have hCard : (Fintype.card WalshSample : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card WalshSample : ℝ)⁻¹ * ∑ _ω : WalshSample, 1 / 40 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ω _ => h ω)) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc, inv_mul_cancel₀ hCard, one_mul]

private abbrev Pair := Fin 4 × Fin 4
private abbrev Twirl := MatrixMap Pair Pair ℂ
private abbrev Choi := Matrix (Pair × Pair) (Pair × Pair) ℂ

noncomputable local instance {X : Type*} [Fintype X] : ContinuousENorm (Matrix X X ℂ) :=
  inferInstanceAs (ContinuousENorm (X → X → ℂ))

private def op (x : Target) : Matrix Pair Pair ℂ :=
  (x : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (x : Matrix (Fin 4) (Fin 4) ℂ)

private noncomputable def translated (x : Target) (T : Twirl) : Twirl :=
  MatrixMap.conj (op x) ∘ₗ T

private theorem translated_haar [MeasurableSpace Target] [BorelSpace Target] (x : Target) :
    translated x twoQubitHaarTwirl = twoQubitHaarTwirl := by
  ext1 M
  change twoCopyConjugate x (twoQubitHaarTwirl M) = twoQubitHaarTwirl M
  rw [two_qubit_haar_twirl_measure, normalized_haar_two_copy_fixed]

private theorem translated_lower [MeasurableSpace Target] [BorelSpace Target] (x : Target) :
    (translated x walshTwirl - (5 / 8 : ℂ) • twoQubitHaarTwirl).IsCompletelyPositive := by
  have h := walsh_completely_positive_sandwich.1.comp (MatrixMap.conj_isCompletelyPositive (op x))
  change MatrixMap.IsCompletelyPositive (MatrixMap.conj (op x) ∘ₗ (walshTwirl - (5 / 8 : ℂ) • twoQubitHaarTwirl)) at h
  rw [LinearMap.comp_sub, LinearMap.comp_smul] at h
  change (translated x walshTwirl - (5 / 8 : ℂ) • translated x twoQubitHaarTwirl).IsCompletelyPositive at h
  rwa [translated_haar] at h

private theorem translated_upper [MeasurableSpace Target] [BorelSpace Target] (x : Target) :
    ((11 / 8 : ℂ) • twoQubitHaarTwirl - translated x walshTwirl).IsCompletelyPositive := by
  have h := walsh_completely_positive_sandwich.2.comp (MatrixMap.conj_isCompletelyPositive (op x))
  change MatrixMap.IsCompletelyPositive (MatrixMap.conj (op x) ∘ₗ ((11 / 8 : ℂ) • twoQubitHaarTwirl - walshTwirl)) at h
  rw [LinearMap.comp_sub, LinearMap.comp_smul] at h
  change ((11 / 8 : ℂ) • translated x twoQubitHaarTwirl - translated x walshTwirl).IsCompletelyPositive at h
  rwa [translated_haar] at h

private theorem continuous_conjugate_entry (M : Matrix Pair Pair ℂ) (i j : Pair) :
    Continuous (fun x : Target => twoCopyConjugate x M i j) := by
  have hc (a b : Fin 4) :
      Continuous (fun x : Target => (x : Matrix (Fin 4) (Fin 4) ℂ) a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  have hw (a b : Pair) : Continuous (fun x : Target => op x a b) := by
    simp only [op, Matrix.kroneckerMap_apply]
    exact (hc a.1 b.1).mul (hc a.2 b.2)
  change Continuous (fun x : Target => (op x * M * (op x).conjTranspose) i j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply continuous_finsetSum
  intro k _
  apply Continuous.mul
  · apply continuous_finsetSum
    intro l _
    exact (hw _ _).mul continuous_const
  · exact (hw _ _).star

private theorem continuous_translated_choi (T : Twirl) :
    Continuous (fun x : Target => (MatrixMap.choi_matrix (translated x T) : Choi)) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  exact continuous_conjugate_entry (T (Matrix.single a.2 b.2 1)) a.1 b.1

private noncomputable def averagedMap [MeasurableSpace Target] (η : Measure Target)
    (T : Target → Twirl) : Twirl :=
  MatrixMap.choi_equiv.symm (∫ x, MatrixMap.choi_matrix (T x) ∂η)

private theorem averaged_choi [MeasurableSpace Target] (η : Measure Target) (T : Target → Twirl) :
    MatrixMap.choi_matrix (averagedMap η T) = ∫ x, MatrixMap.choi_matrix (T x) ∂η := by
  exact MatrixMap.choi_equiv.apply_symm_apply _

private theorem averaged_preserves_complete_positivity [MeasurableSpace Target] [BorelSpace Target]
    (η : Measure Target) [IsProbabilityMeasure η] (T : Target → Twirl)
    (hcont : Continuous (fun x => (MatrixMap.choi_matrix (T x) : Choi)))
    (hT : ∀ x, (T x).IsCompletelyPositive) : (averagedMap η T).IsCompletelyPositive := by
  let : CompactSpace Target := isCompact_iff_compactSpace.mp complex_unitary_isCompact
  rw [MatrixMap.choi_PSD_iff_CP_map, averaged_choi]
  have hc : Convex ℝ {M : Choi | M.PosSemidef} := by
    intro M hM N hN a b ha hb _
    exact (hM.rsmul ha).add (hN.rsmul hb)
  exact hc.integral_mem Matrix.posSemidef_is_closed
    (Eventually.of_forall fun x => (MatrixMap.choi_PSD_iff_CP_map _).1 (hT x))
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem integral_choi_entry [MeasurableSpace Target] (η : Measure Target)
    (F : Target → Choi) (hF : Integrable F η) (a b : Pair × Pair) :
    (∫ x, F x ∂η) a b = ∫ x, F x a b ∂η := by
  let row : ((Pair × Pair) → (Pair × Pair) → ℂ) →L[ℝ] ((Pair × Pair) → ℂ) :=
    ContinuousLinearMap.proj a
  let entry : ((Pair × Pair) → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj b
  let e := entry.comp row
  change e (∫ x, F x ∂η) = _
  rw [← e.integral_comp_comm hF]
  rfl

private theorem averaged_map_apply [MeasurableSpace Target] (η : Measure Target)
    (T : Target → Twirl) (hT : Integrable (fun x => (T x).choi_matrix) η)
    (M : Matrix Pair Pair ℂ) (i j : Pair) :
    averagedMap η T M i j = ∫ x, T x M i j ∂η := by
  have hEntry (a b : Pair) : Integrable (fun x => M a b * (T x).choi_matrix (i, a) (j, b)) η := by
    let row : ((Pair × Pair) → (Pair × Pair) → ℂ) →L[ℝ] ((Pair × Pair) → ℂ) :=
      ContinuousLinearMap.proj (i, a)
    let col : ((Pair × Pair) → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (j, b)
    exact ((col.comp row).integrable_comp hT).const_mul _
  have hPoint (x : Target) :
      T x M i j = ∑ a, ∑ b, M a b * (T x).choi_matrix (i, a) (j, b) := by
    have h := congrArg (fun L : Twirl => L M i j) (MatrixMap.choi_map_inv (T x))
    exact h.symm
  change (∑ a, ∑ b, M a b * (∫ x, (T x).choi_matrix ∂η) (i, a) (j, b)) = _
  rw [show (fun x => T x M i j) = _ from funext hPoint]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hEntry a b))]
  simp_rw [integral_finsetSum _ (fun b _ => hEntry _ b), integral_choi_entry η _ hT, integral_const_mul]

private theorem averaged_choi_lower [MeasurableSpace Target] [BorelSpace Target]
    (η : Measure Target) [IsProbabilityMeasure η] :
    (averagedMap η (fun x => translated x walshTwirl) -
      (5 / 8 : ℂ) • twoQubitHaarTwirl).IsCompletelyPositive := by
  let B := MatrixMap.choi_equiv ((5 / 8 : ℂ) • twoQubitHaarTwirl)
  let F := fun x : Target => MatrixMap.choi_matrix (translated x walshTwirl)
  have hc : Continuous F := continuous_translated_choi _
  let : CompactSpace Target := isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have h := averaged_preserves_complete_positivity η
    (fun x => translated x walshTwirl - (5 / 8 : ℂ) • twoQubitHaarTwirl)
    (by convert hc.sub continuous_const using 1
        ext1 x
        exact map_sub MatrixMap.choi_equiv _ _) translated_lower
  rw [MatrixMap.choi_PSD_iff_CP_map, averaged_choi] at h
  change (∫ x, MatrixMap.choi_equiv (translated x walshTwirl -
    (5 / 8 : ℂ) • twoQubitHaarTwirl) ∂η).PosSemidef at h
  simp_rw [map_sub] at h
  change (∫ x, F x - B ∂η).PosSemidef at h
  rw [integral_sub (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const B), integral_const, probReal_univ, one_smul] at h
  rw [MatrixMap.choi_PSD_iff_CP_map]
  change (MatrixMap.choi_equiv (averagedMap η (fun x => translated x walshTwirl) -
    (5 / 8 : ℂ) • twoQubitHaarTwirl)).PosSemidef
  rw [map_sub]
  simpa only [averagedMap, LinearEquiv.apply_symm_apply] using h

private theorem averaged_choi_upper [MeasurableSpace Target] [BorelSpace Target]
    (η : Measure Target) [IsProbabilityMeasure η] :
    ((11 / 8 : ℂ) • twoQubitHaarTwirl -
      averagedMap η (fun x => translated x walshTwirl)).IsCompletelyPositive := by
  let B := MatrixMap.choi_equiv ((11 / 8 : ℂ) • twoQubitHaarTwirl)
  let F := fun x : Target => MatrixMap.choi_matrix (translated x walshTwirl)
  have hc : Continuous F := continuous_translated_choi _
  let : CompactSpace Target := isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have h := averaged_preserves_complete_positivity η
    (fun x => (11 / 8 : ℂ) • twoQubitHaarTwirl - translated x walshTwirl)
    (by convert continuous_const.sub hc using 1
        ext1 x
        exact map_sub MatrixMap.choi_equiv _ _) translated_upper
  rw [MatrixMap.choi_PSD_iff_CP_map, averaged_choi] at h
  change (∫ x, MatrixMap.choi_equiv ((11 / 8 : ℂ) • twoQubitHaarTwirl -
    translated x walshTwirl) ∂η).PosSemidef at h
  simp_rw [map_sub] at h
  change (∫ x, B - F x ∂η).PosSemidef at h
  rw [integral_sub (integrable_const B)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const, probReal_univ, one_smul] at h
  rw [MatrixMap.choi_PSD_iff_CP_map]
  change (MatrixMap.choi_equiv ((11 / 8 : ℂ) • twoQubitHaarTwirl -
    averagedMap η (fun x => translated x walshTwirl))).PosSemidef
  rw [map_sub]
  simpa only [averagedMap, LinearEquiv.apply_symm_apply] using h

private theorem two_copy_conjugate_mul (x v : Target) (M : Matrix Pair Pair ℂ) :
    twoCopyConjugate x (twoCopyConjugate v M) = twoCopyConjugate (x * v) M := by
  change op x * (op v * M * (op v).conjTranspose) * (op x).conjTranspose =
    op (x * v) * M * (op (x * v)).conjTranspose
  have h : op (x * v) = op x * op v := by
    change (((x : Matrix (Fin 4) (Fin 4) ℂ) * (v : Matrix (Fin 4) (Fin 4) ℂ)) ⊗ₖ
      ((x : Matrix (Fin 4) (Fin 4) ℂ) * (v : Matrix (Fin 4) (Fin 4) ℂ))) = _
    exact Matrix.mul_kronecker_mul _ _ _ _
  rw [h, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem translated_sample_average [MeasurableSpace Target] [BorelSpace Target]
    (x : Target) (M : Matrix Pair Pair ℂ) :
    translated x walshTwirl M =
      (Fintype.card WalshSample : ℂ)⁻¹ • (∑ ω : WalshSample, twoCopyConjugate (x * walshTarget ω) M) := by
  have hW : walshTwirl M = (Fintype.card WalshSample : ℂ)⁻¹ •
      (∑ ω : WalshSample, twoCopyConjugate (walshTarget ω) M) := by
    ext i j
    rw [walsh_twirl_measure M]
    change (∫ v, twoCopyConjugate v M i j ∂walshEnsemble) = _
    rw [integral_walshEnsemble]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  change MatrixMap.conj (op x) (walshTwirl M) = _
  rw [hW, map_smul, map_sum]
  simp_rw [show ∀ K : Matrix Pair Pair ℂ, MatrixMap.conj (op x) K = twoCopyConjugate x K
    from fun _ => rfl, two_copy_conjugate_mul]

private theorem averaged_twirl_smoothed [MeasurableSpace Target] [BorelSpace Target]
    (η : Measure Target) [IsProbabilityMeasure η] (M : Matrix Pair Pair ℂ) :
    averagedMap η (fun x => translated x walshTwirl) M = twoCopyTwirlMeasure (smoothedWalsh η) M := by
  let : CompactSpace Target := isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hct := continuous_translated_choi walshTwirl
  have hInt : Integrable (fun x : Target => (translated x walshTwirl).choi_matrix) η :=
    hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext i j
  rw [averaged_map_apply η _ hInt]
  simp_rw [translated_sample_average, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  let f := fun x : Target => twoCopyConjugate x M i j
  let μ := fun ω : WalshSample => η.map (fun x : Target => x * walshTarget ω)
  have hf : Continuous f := continuous_conjugate_entry M i j
  have hMeas (ω : WalshSample) : Measurable (fun x : Target => x * walshTarget ω) := measurable_mul_const _
  have hProb (ω : WalshSample) : IsProbabilityMeasure (μ ω) := by
    constructor
    rw [Measure.map_apply (hMeas ω) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hM (ω : WalshSample) : Integrable f (μ ω) := by
    have := hProb ω
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF (ω : WalshSample) : Integrable (fun x : Target => f (x * walshTarget ω)) η :=
    (hf.comp (continuous_mul_const _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, (Fintype.card WalshSample : ℂ)⁻¹ * (∑ ω, f (x * walshTarget ω)) ∂η) =
    ∫ x, f x ∂meanMeasure μ
  rw [integral_const_mul, integral_finsetSum _ (fun ω _ => hF ω), mean_measure_integral _ _ hM]
  simp_rw [show ∀ ω, (∫ x, f x ∂μ ω) = _ from fun ω =>
    integral_map (hMeas ω).aemeasurable hf.aestronglyMeasurable]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

private theorem integral_affine_residual {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H S : Measure X) [IsFiniteMeasure S] (t : NNReal)
    (hdom : t • S ≤ (1 + t : NNReal) • H)
    (f : X → E) (hfH : Integrable f H) (hfS : Integrable f S) :
    (∫ x, f x ∂((1 + t : NNReal) • H - t • S)) =
      (1 + (t : ℝ)) • (∫ x, f x ∂H) - (t : ℝ) • (∫ x, f x ∂S) := by
  let μ := (1 + t : NNReal) • H - t • S
  have hμ : Integrable f μ := hfH.smul_measure_nnreal.mono_measure Measure.sub_le
  have hs : Integrable f (t • S) := hfS.smul_measure_nnreal
  have h := integral_add_measure hμ hs
  rw [show μ + t • S = _ from Measure.sub_add_cancel_of_le hdom,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure] at h
  change (((1 + t : NNReal) : ℝ)) • (∫ x, f x ∂H) =
    (∫ x, f x ∂μ) + (t : ℝ) • (∫ x, f x ∂S) at h
  simpa only [NNReal.coe_add, NNReal.coe_one] using eq_sub_of_add_eq h.symm

private theorem probability_affine_residual {X : Type*} [MeasurableSpace X]
    (H S : Measure X) [IsProbabilityMeasure H] [IsProbabilityMeasure S] (t : NNReal)
    (hdom : t • S ≤ (1 + t : NNReal) • H) :
    IsProbabilityMeasure ((1 + t : NNReal) • H - t • S) := by
  constructor
  rw [Measure.sub_apply MeasurableSet.univ hdom]
  simp only [Measure.smul_apply, measure_univ]
  change (((1 + t : NNReal) : ℝ≥0∞) * 1) - (t : ℝ≥0∞) * 1 = 1
  rw [mul_one, mul_one, ENNReal.coe_add, ENNReal.coe_one]
  exact ENNReal.add_sub_cancel_right ENNReal.coe_ne_top

private theorem twirl_affine_residual [MeasurableSpace Target] [BorelSpace Target]
    (η S : Measure Target) [IsProbabilityMeasure η] [IsProbabilityMeasure S]
    (t : NNReal) (hdom : t • S ≤ (1 + t : NNReal) • normalizedUnitaryHaar)
    (hS : ∀ M, averagedMap η (fun x => translated x walshTwirl) M = twoCopyTwirlMeasure S M)
    (M : Matrix Pair Pair ℂ) :
    (((1 + (t : ℂ)) • twoQubitHaarTwirl -
      (t : ℂ) • averagedMap η (fun x => translated x walshTwirl)) : Twirl) M =
      twoCopyTwirlMeasure ((1 + t : NNReal) • normalizedUnitaryHaar - t • S) M := by
  ext i j
  let : CompactSpace Target := isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hc := continuous_conjugate_entry M i j
  have hiH := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _ : HasCompactSupport (fun x : Target => twoCopyConjugate x M i j))
      (μ := normalizedUnitaryHaar)
  have hiS := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _ : HasCompactSupport (fun x : Target => twoCopyConjugate x M i j))
      (μ := S)
  simp only [LinearMap.sub_apply, Matrix.sub_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [two_qubit_haar_twirl_measure, hS]
  change (1 + (t : ℂ)) * (∫ x, twoCopyConjugate x M i j ∂normalizedUnitaryHaar) -
    (t : ℂ) * (∫ x, twoCopyConjugate x M i j ∂S) =
      ∫ x, twoCopyConjugate x M i j ∂((1 + t : NNReal) • normalizedUnitaryHaar - t • S)
  rw [integral_affine_residual _ _ t hdom _ hiH hiS]
  simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_one]

private theorem residual_cp_sandwich [MeasurableSpace Target] [BorelSpace Target]
    (η : Measure Target) [IsProbabilityMeasure η] (t : NNReal) :
    let T := averagedMap η (fun x => translated x walshTwirl)
    let R : Twirl := (1 + (t : ℂ)) • twoQubitHaarTwirl - (t : ℂ) • T
    (R - (1 - ((t : ℝ) * (3 / 8) : ℝ) : ℂ) • twoQubitHaarTwirl).IsCompletelyPositive ∧
      ((1 + ((t : ℝ) * (3 / 8) : ℝ) : ℂ) • twoQubitHaarTwirl - R).IsCompletelyPositive := by
  let T := averagedMap η (fun x => translated x walshTwirl)
  let R : Twirl := (1 + (t : ℂ)) • twoQubitHaarTwirl - (t : ℂ) • T
  change (R - (1 - ((t : ℝ) * (3 / 8) : ℝ) : ℂ) • twoQubitHaarTwirl).IsCompletelyPositive ∧
    ((1 + ((t : ℝ) * (3 / 8) : ℝ) : ℂ) • twoQubitHaarTwirl - R).IsCompletelyPositive
  have ht : (0 : ℂ) ≤ (t : ℂ) := Complex.zero_le_real.mpr t.coe_nonneg
  have hL : R - (1 - ((t : ℝ) * (3 / 8) : ℝ) : ℂ) • twoQubitHaarTwirl =
      (t : ℂ) • ((11 / 8 : ℂ) • twoQubitHaarTwirl - T) := by
    dsimp only [R]
    push_cast
    module
  have hU : (1 + ((t : ℝ) * (3 / 8) : ℝ) : ℂ) • twoQubitHaarTwirl - R =
      (t : ℂ) • (T - (5 / 8 : ℂ) • twoQubitHaarTwirl) := by
    dsimp only [R]
    push_cast
    module
  rw [hL, hU]
  exact ⟨(averaged_choi_upper η).smul ht, (averaged_choi_lower η).smul ht⟩

private theorem squared_mean_le_second [MeasurableSpace Target] [BorelSpace Target]
    (S : Measure Target) [IsProbabilityMeasure S] :
    (∫ x, grad x ∂S)^2 ≤ ∫ x, (grad x)^2 ∂S := by
  let : CompactSpace Target := isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hL : MemLp grad 2 S :=
    grad_continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := ProbabilityTheory.variance_nonneg grad S
  rw [ProbabilityTheory.variance_eq_sub hL] at h
  exact sub_nonneg.mp h

private theorem smoothed_witness [MeasurableSpace Target] [BorelSpace Target]
    (δ : NNReal) (hδ : 0 < δ) :
    ∃ (η S : Measure Target) (t : NNReal), IsProbabilityMeasure η ∧ IsProbabilityMeasure S ∧
      (∀ M, averagedMap η (fun x => translated x walshTwirl) M = twoCopyTwirlMeasure S M) ∧
      t • S ≤ (1 + t : NNReal) • normalizedUnitaryHaar ∧
      0 < (t : ℝ) ∧ (t : ℝ) ≤ 1 / 2 ∧ t ≤ δ ∧ (∫ x, (grad x)^2 ∂S) ≤ 1 / 40 := by
  obtain ⟨O, hO, h1, hg⟩ := exists_low_gradient_neighborhood
  let H : Measure Target := normalizedUnitaryHaar
  let m := H O
  let η := m⁻¹ • H.restrict O
  let S := smoothedWalsh η
  let t : NNReal := min (m.toNNReal / 2) δ
  let : IsProbabilityMeasure η := probability_restricted_haar O hO h1
  let : IsProbabilityMeasure S := smoothed_walsh_probability η
  let : Measure.IsHaarMeasure H := by
    unfold H normalizedUnitaryHaar
    infer_instance
  have hpos : 0 < m := hO.measure_pos H ⟨1, h1⟩
  have hfin : m ≠ ∞ := measure_ne_top H O
  have hm : m ≤ 1 := (measure_mono (Set.subset_univ O)).trans_eq measure_univ
  have hη : η ≤ m⁻¹ • H := by
    refine Measure.le_iff.mpr fun A _ => ?_
    change m⁻¹ * H.restrict O A ≤ m⁻¹ * H A
    exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self A) zero_le
  have hS : S ≤ m⁻¹ • H := smoothed_walsh_le η m⁻¹ hη
  have hnorm : ((m.toNNReal / 2 : NNReal) : ℝ≥0∞) = m / 2 := by
    rw [ENNReal.coe_div (by norm_num : (2 : NNReal) ≠ 0), ENNReal.coe_toNNReal hfin, ENNReal.coe_ofNat]
  have htM : (t : ℝ≥0∞) ≤ m / 2 := by
    rw [← hnorm]
    exact ENNReal.coe_le_coe.mpr (min_le_left _ _)
  have hhalf : (t : ℝ≥0∞) * m⁻¹ ≤ (1 / 2 : ℝ≥0∞) := by
    calc
      _ ≤ m / 2 * m⁻¹ := mul_le_mul_of_nonneg_right htM zero_le
      _ = _ := by
        rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hpos.ne' hfin, one_mul, one_div]
  have hdom : t • S ≤ (1 + t : NNReal) • H := by
    change (t : ℝ≥0∞) • S ≤ ((1 + t : NNReal) : ℝ≥0∞) • H
    calc
      _ ≤ (t : ℝ≥0∞) • (m⁻¹ • H) := by
        refine Measure.le_iff.mpr fun A _ => ?_
        change (t : ℝ≥0∞) * S A ≤ (t : ℝ≥0∞) * (m⁻¹ • H) A
        exact mul_le_mul_of_nonneg_left (hS A) zero_le
      _ ≤ (1 / 2 : ℝ≥0∞) • H := by
        rw [smul_smul]
        refine Measure.le_iff.mpr fun A _ => ?_
        change ((t : ℝ≥0∞) * m⁻¹) * H A ≤ (1 / 2 : ℝ≥0∞) * H A
        exact mul_le_mul_of_nonneg_right hhalf zero_le
      _ ≤ _ := by
        refine Measure.le_iff.mpr fun A _ => ?_
        change (1 / 2 : ℝ≥0∞) * H A ≤ (((1 + t : NNReal) : ℝ≥0∞)) * H A
        rw [ENNReal.coe_add, ENNReal.coe_one]
        apply mul_le_mul_of_nonneg_right _ zero_le
        exact (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1).trans le_self_add
  refine ⟨η, S, t, inferInstance, inferInstance, averaged_twirl_smoothed η, hdom, ?_, ?_, min_le_right _ _, ?_⟩
  · change (0 : ℝ) < (min (m.toNNReal / 2) δ : NNReal)
    exact_mod_cast lt_min (div_pos (ENNReal.toNNReal_pos hpos.ne' hfin) (by norm_num)) hδ
  · have hBound : (t : ℝ) ≤ m.toReal / 2 := by
      simpa only [NNReal.coe_div, NNReal.coe_ofNat, ENNReal.coe_toNNReal_eq_toReal] using
        (NNReal.coe_le_coe.mpr (min_le_left (m.toNNReal / 2) δ) :
          (t : ℝ) ≤ ((m.toNNReal / 2 : NNReal) : ℝ))
    have h : m.toReal ≤ 1 := by simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hm
    linarith
  · apply smoothed_walsh_second_small η
    intro ω
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact hg x hx ω

/-- Even arbitrarily close to the exact-design condition, the strong
two-copy CP sandwich in Appendix F does not bound the actual two-qubit
gradient variance above by `1 + ε` times its Haar value. -/
theorem two_qubit_walsh_upper_variance_counterexample
    [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℂ)] [BorelSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
    (δ : ℝ) (hδ : 0 < δ) :
    let g := fun v => deriv (fun t => twoQubitFlatCost t v) 0
    let var := fun μ : Measure (Matrix.unitaryGroup (Fin 4) ℂ) =>
      (∫ x, (g x)^2 ∂μ) - (∫ x, g x ∂μ)^2
    ∃ (ε : ℝ) (ν : Measure (Matrix.unitaryGroup (Fin 4) ℂ))
        (T : MatrixMap (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ),
      0 < ε ∧ ε < δ ∧ ε ≤ 3 / 16 ∧ IsProbabilityMeasure ν ∧
      (∀ M, T M = twoCopyTwirlMeasure ν M) ∧
      (T - (1 - (ε : ℂ)) • twoQubitHaarTwirl).IsCompletelyPositive ∧
      ((1 + (ε : ℂ)) • twoQubitHaarTwirl - T).IsCompletelyPositive ∧
      (1 + ε) * var normalizedUnitaryHaar < var ν := by
  have hδ' : 0 < Real.toNNReal δ := Real.toNNReal_pos.mpr hδ
  obtain ⟨η, S, t, hη, hSprob, hS, hdom, ht, ht', htδ, hb⟩ :=
    smoothed_witness (Real.toNNReal δ) hδ'
  have hBound : (t : ℝ) ≤ δ := by
    simpa [Real.coe_toNNReal δ hδ.le] using (NNReal.coe_le_coe.mpr htδ)
  have := hη
  have := hSprob
  let H : Measure Target := normalizedUnitaryHaar
  let R : Measure Target := (1 + t : NNReal) • H - t • S
  have hR : IsProbabilityMeasure R := probability_affine_residual H S t hdom
  let T : Twirl := (1 + (t : ℂ)) • twoQubitHaarTwirl -
    (t : ℂ) • averagedMap η (fun x => translated x walshTwirl)
  have hCP := residual_cp_sandwich η t
  refine ⟨(t : ℝ) * (3 / 8), R, T, mul_pos ht (by norm_num), by linarith, by linarith, hR,
    twirl_affine_residual η S t hdom hS, hCP.1, hCP.2, ?_⟩
  let a := ∫ x, grad x ∂S
  let b := ∫ x, (grad x)^2 ∂S
  have hV : (∫ x, (grad x)^2 ∂H) - (∫ x, grad x ∂H)^2 = 1 / 10 :=
    two_qubit_flat_haar_variance
  have hM : (∫ x, grad x ∂H) = 0 := two_qubit_flat_haar_mean_zero
  have h2 : (∫ x, (grad x)^2 ∂H) = 1 / 10 := by simpa [hM] using hV
  let : CompactSpace Target := isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have haff (f : Target → ℝ) (hf : Continuous f) :
      (∫ x, f x ∂R) = (1 + (t : ℝ)) * (∫ x, f x ∂H) - (t : ℝ) * (∫ x, f x ∂S) :=
    integral_affine_residual H S t hdom f
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  change (1 + (t : ℝ) * (3 / 8)) *
    ((∫ x, (grad x)^2 ∂H) - (∫ x, grad x ∂H)^2) <
      (∫ x, (grad x)^2 ∂R) - (∫ x, grad x ∂R)^2
  rw [hV, haff (fun x => (grad x)^2) (grad_continuous.pow 2), haff grad grad_continuous, h2, hM, mul_zero, zero_sub]
  simpa only [neg_mul] using affine_residual_strict_bound t a b ht ht' (squared_mean_le_second S) hb

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
