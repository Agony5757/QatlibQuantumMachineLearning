module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.ApproximateVariance
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.Concentration
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.LayeredGenerator
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Asymptotic variance bounds and Chebyshev concentration for continuous Haar,
probability 2-design, layered product-reference, and measure-dominated targets. -/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

section ChebyshevAndMoments

variable {N : Type*} [Fintype N] [DecidableEq N]

private theorem continuous_entry (i j : N) :
    Continuous (fun v : Matrix.unitaryGroup N ℂ => (v : Matrix N N ℂ) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem continuous_trace_conjugation (H B : Matrix N N ℂ) :
    Continuous (fun v : Matrix.unitaryGroup N ℂ =>
      ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose * B).trace.re) := by
  have hx : Continuous (fun v : Matrix.unitaryGroup N ℂ =>
      ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose * B).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
    exact (continuous_finsetSum _ (fun k _ =>
      (continuous_finsetSum _ (fun l _ => (continuous_entry i l).mul continuous_const)).mul
        (continuous_entry j k).star)).mul continuous_const
  exact Complex.continuous_re.comp hx

private theorem continuous_unitary_gradient (H G : Matrix N N ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ) :
    Continuous (fun v => deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ) := by
  have hVal (v : Matrix.unitaryGroup N ℂ) :
      deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ =
        ((v : Matrix N N ℂ) * H * (v : Matrix N N ℂ).conjTranspose *
          densityTangent G (pureDensity ((U θ : Matrix N N ℂ).mulVec ψ))).trace.re :=
    (learning_cost_hasDerivAt H G hG U θ ψ hU v).deriv
  rw [funext hVal]
  exact continuous_trace_conjugation H _

private theorem compact_centered_integral_sq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : Continuous g) :
    (∫ x, (g x - ∫ y, g y ∂μ)^2 ∂μ) = (∫ x, (g x)^2 ∂μ) - (∫ x, g x ∂μ)^2 := by
  let m := ∫ y, g y ∂μ
  have h1 : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x => (g x)^2) μ :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : Integrable (fun x => (g x)^2 - (2 * m) * g x) μ :=
    h2.sub (h1.const_mul (2 * m))
  calc
    (∫ x, (g x - m)^2 ∂μ)
        = ∫ x, (g x)^2 - (2 * m) * g x + m^2 ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    _ = (∫ x, (g x)^2 ∂μ) - 2 * m * m + m^2 := by
          rw [integral_add hsub (integrable_const (m^2)),
            integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul]
          simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
          ring
    _ = (∫ x, (g x)^2 ∂μ) - m^2 := by ring

private theorem compact_variance_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : Continuous g) :
    0 ≤ (∫ x, (g x)^2 ∂μ) - (∫ x, g x ∂μ)^2 := by
  rw [← compact_centered_integral_sq μ g hg]
  exact integral_nonneg fun _ => sq_nonneg _

private theorem compact_chebyshev {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hg : Continuous g) (c : ℝ) (hc : 0 < c) :
    μ.real {x | c ≤ |g x - ∫ y, g y ∂μ|} ≤
      ((∫ x, (g x)^2 ∂μ) - (∫ x, g x ∂μ)^2) / c^2 := by
  let m := ∫ y, g y ∂μ
  let s : Set X := {x | c ≤ |g x - m|}
  have hs : MeasurableSet s :=
    measurableSet_Ici.preimage (hg.sub continuous_const).abs.measurable
  have hf : Integrable (fun x => (g x - m)^2) μ :=
    ((hg.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconst : IntegrableOn (fun _ : X => c^2) s μ :=
    integrableOn_const (measure_ne_top μ s)
  have hbound : μ.real s * c^2 ≤ ∫ x, (g x - m)^2 ∂μ := calc
    μ.real s * c^2 = ∫ _ in s, c^2 ∂μ := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in s, (g x - m)^2 ∂μ := by
      refine setIntegral_mono_on hconst hf.integrableOn hs fun x hx => ?_
      have hsq : c^2 ≤ |g x - m|^2 := pow_le_pow_left₀ hc.le hx 2
      simpa only [sq_abs] using hsq
    _ ≤ ∫ x, (g x - m)^2 ∂μ :=
      setIntegral_le_integral hf (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  rw [le_div_iff₀ (sq_pos_of_pos hc), ← compact_centered_integral_sq μ g hg]
  exact hbound

private theorem trace_sq_nonneg_of_hermitian (H : Matrix N N ℂ) (hH : H.IsHermitian) :
    0 ≤ (H ^ 2).trace.re := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self H).trace_nonneg
  rw [hH.eq, ← pow_two] at h
  exact (Complex.nonneg_iff.mp h).1

/-- A probability 2-design has bounded centered gradient variance when the
observable square trace is at most dimension times `A` and the generator
square norm is at most `B`. -/
theorem measure_design_gradient_variance_le
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)]
    (μ : Measure (Matrix.unitaryGroup N ℂ)) [IsProbabilityMeasure μ]
    (hm₁ : MatchesFirstMomentMeasure μ) (hm₂ : MatchesSecondMomentMeasure μ)
    (H G : Matrix N N ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ)
    (hd : 2 ≤ Fintype.card N) (A B : ℝ)
    (htrace : (H ^ 2).trace.re ≤ A * (Fintype.card N : ℝ)) (hnorm : ‖G ^ 2‖ ≤ B) :
    let g := fun v => deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ
    (∫ v, (g v)^2 ∂μ) - (∫ v, g v ∂μ)^2 ≤ 4 * A * B / (Fintype.card N : ℝ) := by
  dsimp only
  rw [measure_design_gradient_variance μ hm₁ hm₂ H G hH hG U θ ψ hψ hU]
  let V := (U θ : Matrix N N ℂ)
  have hunit : V.conjTranspose * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (U θ).property
  have hχ : star (V.mulVec ψ) ⬝ᵥ V.mulVec ψ = 1 := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit,
      Matrix.vecMul_one, hψ]
  have hd0 : 0 < (Fintype.card N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ) < 2) hd)
  apply (variance_formula_le H G hH hG (V.mulVec ψ) hχ hd).trans
  calc
    4 * (H ^ 2).trace.re * ‖G ^ 2‖ / (Fintype.card N : ℝ) ^ 2
        ≤ 4 * (A * (Fintype.card N : ℝ)) * B / (Fintype.card N : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left htrace (by norm_num)) hnorm
            (norm_nonneg _) (mul_nonneg (by norm_num)
              ((trace_sq_nonneg_of_hermitian H hH).trans htrace))
    _ = 4 * A * B / (Fintype.card N : ℝ) := by
      field_simp

/-- Under normalized Haar targets, the actual gradient variance is bounded by
`4 * A * B / d` under the trace and generator-norm budgets of Corollary 3. -/
theorem normalized_haar_gradient_variance_le
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]
    (H G : Matrix N N ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ)
    (hd : 2 ≤ Fintype.card N) (A B : ℝ)
    (htrace : (H ^ 2).trace.re ≤ A * (Fintype.card N : ℝ)) (hnorm : ‖G ^ 2‖ ≤ B) :
    let g := fun v => deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ
    (∫ v, (g v)^2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 ≤
      4 * A * B / (Fintype.card N : ℝ) :=
  measure_design_gradient_variance_le normalizedUnitaryHaar
    normalized_haar_matches_first_moment (normalized_haar_matches_second_moment (by omega))
    H G hH hG U θ ψ hψ hU hd A B htrace hnorm

/-- Chebyshev's inequality around the distribution's own mean for the actual
learning gradient under any Borel probability measure on target unitaries. -/
theorem probability_gradient_chebyshev
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]
    (ν : Measure (Matrix.unitaryGroup N ℂ)) [IsProbabilityMeasure ν]
    (H G : Matrix N N ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ)
    (c : ℝ) (hc : 0 < c) :
    let g := fun v => deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ
    ν.real {v | c ≤ |g v - ∫ w, g w ∂ν|} ≤
      ((∫ v, (g v)^2 ∂ν) - (∫ v, g v ∂ν)^2) / c^2 := by
  let : CompactSpace (Matrix.unitaryGroup N ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  exact compact_chebyshev ν _ (continuous_unitary_gradient H G hG U θ ψ hU) c hc

/-- Equation (7) of the source: Chebyshev's inequality around zero for the
actual gradient under any Borel probability measure matching the first Haar moment. -/
theorem measure_design_gradient_chebyshev
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]
    (μ : Measure (Matrix.unitaryGroup N ℂ)) [IsProbabilityMeasure μ]
    (hm₁ : MatchesFirstMomentMeasure μ)
    (H G : Matrix N N ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ)
    (c : ℝ) (hc : 0 < c) :
    let g := fun v => deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ
    μ.real {v | c ≤ |g v|} ≤ ((∫ v, (g v)^2 ∂μ) - (∫ v, g v ∂μ)^2) / c^2 := by
  dsimp only
  have hmean := measure_design_mean_gradient_zero μ hm₁ H G hG U θ ψ hU
  have h := probability_gradient_chebyshev μ H G hG U θ ψ hU c hc
  simpa only [hmean, sub_zero] using h

/-- Chebyshev's inequality Eq. (7) and the explicit `1 / d` tail bound for
normalized Haar targets under the trace and generator-norm budgets of Corollary 3. -/
theorem normalized_haar_gradient_chebyshev
    [MeasurableSpace (Matrix.unitaryGroup N ℂ)] [BorelSpace (Matrix.unitaryGroup N ℂ)]
    (H G : Matrix N N ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ)
    (hd : 2 ≤ Fintype.card N) (A B : ℝ)
    (htrace : (H ^ 2).trace.re ≤ A * (Fintype.card N : ℝ)) (hnorm : ‖G ^ 2‖ ≤ B)
    (c : ℝ) (hc : 0 < c) :
    let g := fun v => deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ
    normalizedUnitaryHaar.real {v | c ≤ |g v|} ≤
      ((∫ v, (g v)^2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2) / c^2 ∧
    normalizedUnitaryHaar.real {v | c ≤ |g v|} ≤
      4 * A * B / ((Fintype.card N : ℝ) * c^2) := by
  dsimp only
  have hCheb := measure_design_gradient_chebyshev normalizedUnitaryHaar
    normalized_haar_matches_first_moment H G hG U θ ψ hU c hc
  have hVar := normalized_haar_gradient_variance_le H G hH hG U θ ψ hψ hU hd A B htrace hnorm
  refine ⟨hCheb, hCheb.trans ?_⟩
  calc
    ((∫ v, (deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ)^2 ∂normalizedUnitaryHaar) -
      (∫ v, deriv (fun t => learningCost H (pureDensity ψ) (U t) v) θ ∂normalizedUnitaryHaar)^2) / c^2
        ≤ (4 * A * B / (Fintype.card N : ℝ)) / c^2 :=
          div_le_div_of_nonneg_right hVar (sq_nonneg c)
    _ = 4 * A * B / ((Fintype.card N : ℝ) * c^2) := by
      rw [div_div]

end ChebyshevAndMoments

section AsymptoticCorollary3

/-- Corollary 3, Eq. (11), for continuous or discrete Borel probability 2-designs.
The moment hypotheses hold eventually so dimension `2^0 = 1` does not make the
statement vacuous. -/
theorem measure_design_gradient_variance_bigO
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    [∀ n, MeasurableSpace (Matrix.unitaryGroup (I n) ℂ)]
    [∀ n, BorelSpace (Matrix.unitaryGroup (I n) ℂ)]
    (hdim : ∀ n, Fintype.card (I n) = 2 ^ n)
    (μ : ∀ n, Measure (Matrix.unitaryGroup (I n) ℂ))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hm₁ : ∀ᶠ n in Filter.atTop, MatchesFirstMomentMeasure (μ n))
    (hm₂ : ∀ᶠ n in Filter.atTop, MatchesSecondMomentMeasure (μ n))
    (H G : ∀ n, Matrix (I n) (I n) ℂ)
    (hH : ∀ n, (H n).IsHermitian) (hG : ∀ n, (G n).IsHermitian)
    (U : ∀ n, ℝ → Matrix.unitaryGroup (I n) ℂ) (θ : ℕ → ℝ)
    (ψ : ∀ n, I n → ℂ) (hψ : ∀ n, star (ψ n) ⬝ᵥ ψ n = 1)
    (hU : ∀ n i j, HasDerivAt (fun t => (U n t : Matrix (I n) (I n) ℂ) i j)
      (((-Complex.I) • G n * (U n (θ n) : Matrix (I n) (I n) ℂ)) i j) (θ n))
    (V : ∀ n, Matrix.unitaryGroup (I n) ℂ) (localGen : ∀ n, Matrix (I n) (I n) ℂ)
    (heffective : ∀ n, G n = (V n : Matrix (I n) (I n) ℂ) * localGen n *
      (V n : Matrix (I n) (I n) ℂ).conjTranspose)
    (A B : ℝ) (hscale : ∀ᶠ n in Filter.atTop,
      ((H n)^2).trace.re ≤ A * (2 : ℝ)^n ∧ ‖(localGen n)^2‖ ≤ B) :
    let g := fun n v => deriv (fun t =>
      learningCost (H n) (pureDensity (ψ n)) (U n t) v) (θ n)
    (fun n => (∫ v, (g n v)^2 ∂(μ n)) - (∫ v, g n v ∂(μ n))^2)
      =O[Filter.atTop] (fun n : ℕ => ((2 : ℝ)^n)⁻¹) := by
  dsimp only
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨4 * A * B, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hm₁, hm₂, hscale] with n hn h1 h2 hs
  have hd : 2 ≤ Fintype.card (I n) := by
    rw [hdim]
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hn
  have htrace : ((H n)^2).trace.re ≤ A * (Fintype.card (I n) : ℝ) := by
    simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hs.1
  have hgNorm : ‖(G n)^2‖ ≤ B := by
    rw [heffective n, conjugate_generator_sq_norm]
    exact hs.2
  have hbound := measure_design_gradient_variance_le (μ n) h1 h2
    (H n) (G n) (hH n) (hG n) (U n) (θ n) (ψ n) (hψ n) (hU n) hd A B htrace hgNorm
  let : CompactSpace (Matrix.unitaryGroup (I n) ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hnonneg := compact_variance_nonneg (μ n) _
    (continuous_unitary_gradient (H n) (G n) (hG n) (U n) (θ n) (ψ n) (hU n))
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hbound

/-- Corollary 3, Eqs. (10)–(11), for continuous normalized Haar targets and an
actual exponential layered circuit with arbitrary fixed unitary prefix and suffix. -/
theorem normalized_haar_layered_gradient_variance_bigO
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    [∀ n, MeasurableSpace (Matrix.unitaryGroup (I n) ℂ)]
    [∀ n, BorelSpace (Matrix.unitaryGroup (I n) ℂ)]
    (hdim : ∀ n, Fintype.card (I n) = 2 ^ n)
    (H G : ∀ n, Matrix (I n) (I n) ℂ)
    (hH : ∀ n, (H n).IsHermitian) (hG : ∀ n, (G n).IsHermitian)
    (P Q : ∀ n, Matrix.unitaryGroup (I n) ℂ) (θ : ℕ → ℝ)
    (ψ : ∀ n, I n → ℂ) (hψ : ∀ n, star (ψ n) ⬝ᵥ ψ n = 1)
    (A B : ℝ) (hscale : ∀ᶠ n in Filter.atTop,
      ((H n)^2).trace.re ≤ A * (2 : ℝ)^n ∧ ‖(G n)^2‖ ≤ B) :
    let g := fun n v => deriv (fun t =>
      learningCost (H n) (pureDensity (ψ n))
        (singleLayerCircuit (G n) (hG n) (P n) (Q n) t) v) (θ n)
    (fun n => (∫ v, (g n v)^2 ∂normalizedUnitaryHaar) -
      (∫ v, g n v ∂normalizedUnitaryHaar)^2)
      =O[Filter.atTop] (fun n : ℕ => ((2 : ℝ)^n)⁻¹) := by
  let G' (n : ℕ) :=
    (P n : Matrix (I n) (I n) ℂ) * G n * (P n : Matrix (I n) (I n) ℂ).conjTranspose
  have hG' (n : ℕ) : (G' n).IsHermitian :=
    Matrix.isHermitian_mul_mul_conjTranspose _ (hG n)
  have hm₁ : ∀ᶠ n in Filter.atTop,
      MatchesFirstMomentMeasure (normalizedUnitaryHaar (N := I n)) :=
    Filter.Eventually.of_forall fun _ => normalized_haar_matches_first_moment
  have hm₂ : ∀ᶠ n in Filter.atTop,
      MatchesSecondMomentMeasure (normalizedUnitaryHaar (N := I n)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    apply normalized_haar_matches_second_moment
    rw [hdim]
    have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hn
    omega
  exact measure_design_gradient_variance_bigO hdim (fun _ => normalizedUnitaryHaar)
    hm₁ hm₂ H G' hH hG'
    (fun n => singleLayerCircuit (G n) (hG n) (P n) (Q n)) θ ψ hψ
    (fun n => single_layer_circuit_hasDerivAt (G n) (hG n) (P n) (Q n) (θ n))
    P G (fun _ => rfl) A B hscale

/-- Asymptotic `O(2⁻ⁿ)` variance concentration under measure domination (`s109`).
This extension bounds target probability measures directly against normalized
Haar on measurable sets, distinct from the `(F2)` CP-order condition refuted
by `e004` and `e006`. -/
theorem measure_order_gradient_variance_bigO
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    [∀ n, MeasurableSpace (Matrix.unitaryGroup (I n) ℂ)]
    [∀ n, BorelSpace (Matrix.unitaryGroup (I n) ℂ)]
    (hdim : ∀ n, Fintype.card (I n) = 2 ^ n)
    (ν : ∀ n, Measure (Matrix.unitaryGroup (I n) ℂ))
    [∀ n, IsProbabilityMeasure (ν n)]
    (ε : ℕ → ℝ)
    (hdom : ∀ᶠ n in Filter.atTop,
      0 ≤ ε n ∧ ε n ≤ 1 ∧
      ENNReal.ofReal (1 - ε n) • normalizedUnitaryHaar ≤ ν n ∧
      ν n ≤ ENNReal.ofReal (1 + ε n) • normalizedUnitaryHaar)
    (H G : ∀ n, Matrix (I n) (I n) ℂ)
    (hH : ∀ n, (H n).IsHermitian) (hG : ∀ n, (G n).IsHermitian)
    (U : ∀ n, ℝ → Matrix.unitaryGroup (I n) ℂ) (θ : ℕ → ℝ)
    (ψ : ∀ n, I n → ℂ) (hψ : ∀ n, star (ψ n) ⬝ᵥ ψ n = 1)
    (hU : ∀ n i j, HasDerivAt (fun t => (U n t : Matrix (I n) (I n) ℂ) i j)
      (((-Complex.I) • G n * (U n (θ n) : Matrix (I n) (I n) ℂ)) i j) (θ n))
    (V : ∀ n, Matrix.unitaryGroup (I n) ℂ) (localGen : ∀ n, Matrix (I n) (I n) ℂ)
    (heffective : ∀ n, G n = (V n : Matrix (I n) (I n) ℂ) * localGen n *
      (V n : Matrix (I n) (I n) ℂ).conjTranspose)
    (A B : ℝ) (hscale : ∀ᶠ n in Filter.atTop,
      ((H n)^2).trace.re ≤ A * (2 : ℝ)^n ∧ ‖(localGen n)^2‖ ≤ B) :
    let g := fun n v => deriv (fun t =>
      learningCost (H n) (pureDensity (ψ n)) (U n t) v) (θ n)
    (fun n => (∫ v, (g n v)^2 ∂(ν n)) - (∫ v, g n v ∂(ν n))^2)
      =O[Filter.atTop] (fun n : ℕ => ((2 : ℝ)^n)⁻¹) := by
  dsimp only
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨8 * A * B, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hdom, hscale] with n hn hd_dom hs
  obtain ⟨hε0, hε1, hlo, hhi⟩ := hd_dom
  have hd : 2 ≤ Fintype.card (I n) := by
    rw [hdim]
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hn
  have htrace : ((H n)^2).trace.re ≤ A * (Fintype.card (I n) : ℝ) := by
    simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hs.1
  have hgNorm : ‖(G n)^2‖ ≤ B := by
    rw [heffective n, conjugate_generator_sq_norm]
    exact hs.2
  have hHaar := normalized_haar_gradient_variance_le (H n) (G n) (hH n) (hG n)
    (U n) (θ n) (ψ n) (hψ n) (hU n) hd A B htrace hgNorm
  have hComp := (measure_order_gradient_variance (ν n) (ε n) hε0 hε1 hlo hhi
    (H n) (G n) (hG n) (U n) (θ n) (ψ n) (hU n)).2
  let : CompactSpace (Matrix.unitaryGroup (I n) ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hCont := continuous_unitary_gradient (H n) (G n) (hG n) (U n) (θ n) (ψ n) (hU n)
  have hnonnegν := compact_variance_nonneg (ν n) _ hCont
  have hnonnegHaar := compact_variance_nonneg normalizedUnitaryHaar _ hCont
  have hA : 0 ≤ A := by
    have hpos : (0 : ℝ) < (2 : ℝ)^n := by positivity
    have hnn := trace_sq_nonneg_of_hermitian (H n) (hH n)
    nlinarith [hs.1]
  have hB : 0 ≤ B := (norm_nonneg _).trans hs.2
  have hbound : (∫ v, (deriv (fun t => learningCost (H n) (pureDensity (ψ n)) (U n t) v) (θ n))^2 ∂(ν n)) -
      (∫ v, deriv (fun t => learningCost (H n) (pureDensity (ψ n)) (U n t) v) (θ n) ∂(ν n))^2 ≤
      8 * A * B / (Fintype.card (I n) : ℝ) := by
    have hmul : (1 + ε n) * (4 * A * B / (Fintype.card (I n) : ℝ)) ≤
        2 * (4 * A * B / (Fintype.card (I n) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hstep := hComp.trans (mul_le_mul_of_nonneg_left hHaar (by linarith))
    dsimp only at hstep
    exact hstep.trans (hmul.trans_eq (by ring))
  rw [Real.norm_eq_abs, abs_of_nonneg hnonnegν, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hbound

end AsymptoticCorollary3

section AsymptoticTheorem5

private theorem continuous_product_reference_gradient
    {S D R I : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] [Fintype I] [Nonempty (S × D)]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (H : I → Matrix S S ℂ) (K : I → Matrix R R ℂ) (hK : ∀ i, (K i).IsHermitian)
    (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ)
    (ψ : I → (S × D) × R → ℂ)
    (hψ : ∀ i, ‖(WithLp.toLp 2 (ψ i) : EuclideanSpace ℂ ((S × D) × R))‖ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ) :
    Continuous (fun v => deriv (fun t => productReferenceEnsembleCost p H K ψ (U t) v) θ) := by
  obtain ⟨q, φ, _, _, _, hCost⟩ := finite_reference_cost_expansion p hp hp' H K hK ψ hψ
  have hDeriv (v : Matrix.unitaryGroup S ℂ) :
      deriv (fun t => productReferenceEnsembleCost p H K ψ (U t) v) θ =
        ∑ ir : I × R, (q ir * (hK ir.1).eigenvalues ir.2) *
          ((v : Matrix S S ℂ) * H ir.1 * (v : Matrix S S ℂ).conjTranspose *
            (densityTangent G (pureDensity ((U θ : Matrix (S × D) (S × D) ℂ).mulVec (φ ir)))).traceRight).trace.re := by
    simp_rw [hCost]
    have hTerm (ir : I × R) :=
      (dilated_learning_cost_hasDerivAt (H ir.1) G hG U θ (φ ir) hU v).const_mul
        (q ir * (hK ir.1).eigenvalues ir.2)
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun ir _ => hTerm ir)).deriv
  rw [funext hDeriv]
  exact continuous_finsetSum _ fun ir _ =>
    continuous_const.mul (continuous_trace_conjugation (H ir.1) _)

/-- For the product-reference setting of Theorem 5, the normalized-Haar variance
bound applies to the actual elementary exponential layer, with all other layers fixed.
This assumes nonnegative normalized mixture weights (`0 ≤ p i`, `∑ i, p i = 1`) and
product reference observables `H i ⊗ K i`, distinct from signed factor decompositions
refuted by `e005`. -/
theorem haar_layered_reference_variance_dim_le
    {S D R I : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] [Fintype I] [Nonempty (S × D)]
    [MeasurableSpace (Matrix.unitaryGroup S ℂ)] [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (hDim : 1 < Fintype.card S)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (H : I → Matrix S S ℂ) (hH : ∀ i, (H i).IsHermitian)
    (K : I → Matrix R R ℂ) (hK : ∀ i, (K i).IsHermitian)
    (G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (P Q : Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ)
    (ψ : I → (S × D) × R → ℂ)
    (hψ : ∀ i, ‖(WithLp.toLp 2 (ψ i) : EuclideanSpace ℂ ((S × D) × R))‖ = 1)
    (A T W L : ℝ) (hT : 0 ≤ T)
    (hTrace : ∀ i, ‖(H i).trace‖ ≤ A * Fintype.card S)
    (hPair : ∀ i j, ‖(H i * H j).trace‖ ≤ T * Fintype.card S)
    (hEigen : ∀ i r, |(hK i).eigenvalues r| ≤ W)
    (hGenerator : ‖G ^ 2‖ ≤ L) :
    let g := fun v =>
      deriv (fun t => productReferenceEnsembleCost p H K ψ (singleLayerCircuit G hG P Q t) v) θ
    (∫ v, g v ^ 2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 ≤
      (8 * W^2 * (T + A^2) * L) / Fintype.card S := by
  let G' := (P : Matrix (S × D) (S × D) ℂ) * G * (P : Matrix (S × D) (S × D) ℂ).conjTranspose
  have hh : G'.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose _ hG
  exact haar_product_reference_variance_dim_le hDim p hp hp' H hH K hK
    G G' hh P rfl (singleLayerCircuit G hG P Q) θ ψ hψ
    (single_layer_circuit_hasDerivAt G hG P Q θ) A T W L hT hTrace hPair hEigen hGenerator

/-- Theorem 5, Eq. (C5), for normalized Haar targets and actual layered
exponential circuits with nonnegative normalized mixtures (`0 ≤ p n i`, `∑ i, p n i = 1`)
of product reference measurements `H n i ⊗ K n i` (distinct from the signed factor
decompositions refuted by `e005`). -/
theorem haar_layered_reference_variance_bigO
    {S D R I : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]
    [∀ n, Fintype (I n)] [∀ n, Nonempty (S n × D n)]
    [∀ n, MeasurableSpace (Matrix.unitaryGroup (S n) ℂ)]
    [∀ n, BorelSpace (Matrix.unitaryGroup (S n) ℂ)]
    (hdim : ∀ n, Fintype.card (S n) = 2 ^ n)
    (p : ∀ n, I n → ℝ) (hp : ∀ n i, 0 ≤ p n i) (hp' : ∀ n, ∑ i, p n i = 1)
    (H : ∀ n, I n → Matrix (S n) (S n) ℂ) (hH : ∀ n i, (H n i).IsHermitian)
    (K : ∀ n, I n → Matrix (R n) (R n) ℂ) (hK : ∀ n i, (K n i).IsHermitian)
    (G : ∀ n, Matrix (S n × D n) (S n × D n) ℂ) (hG : ∀ n, (G n).IsHermitian)
    (P Q : ∀ n, Matrix.unitaryGroup (S n × D n) ℂ) (θ : ℕ → ℝ)
    (ψ : ∀ n, I n → (S n × D n) × R n → ℂ)
    (hψ : ∀ n i, ‖(WithLp.toLp 2 (ψ n i) : EuclideanSpace ℂ ((S n × D n) × R n))‖ = 1)
    (A T W L : ℝ) (hT : 0 ≤ T)
    (hscale : ∀ᶠ n in Filter.atTop,
      (∀ i, ‖(H n i).trace‖ ≤ A * (2 : ℝ)^n) ∧
      (∀ i j, ‖(H n i * H n j).trace‖ ≤ T * (2 : ℝ)^n) ∧
      (∀ i r, |(hK n i).eigenvalues r| ≤ W) ∧
      ‖(G n)^2‖ ≤ L) :
    let g := fun n v => deriv (fun t =>
      productReferenceEnsembleCost (p n) (H n) (K n) (ψ n)
        (singleLayerCircuit (G n) (hG n) (P n) (Q n) t) v) (θ n)
    (fun n => (∫ v, (g n v)^2 ∂normalizedUnitaryHaar) -
      (∫ v, g n v ∂normalizedUnitaryHaar)^2)
      =O[Filter.atTop] (fun n : ℕ => ((2 : ℝ)^n)⁻¹) := by
  dsimp only
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨8 * W^2 * (T + A^2) * L, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hscale] with n hn hs
  obtain ⟨hTr, hPr, hEig, hGen⟩ := hs
  have hDim : 1 < Fintype.card (S n) := by
    rw [hdim]
    have h2 : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hn
    omega
  have hTr' : ∀ i, ‖(H n i).trace‖ ≤ A * Fintype.card (S n) := by
    simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hTr
  have hPr' : ∀ i j, ‖(H n i * H n j).trace‖ ≤ T * Fintype.card (S n) := by
    simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hPr
  have hbound := haar_layered_reference_variance_dim_le hDim (p n) (hp n) (hp' n)
    (H n) (hH n) (K n) (hK n) (G n) (hG n) (P n) (Q n) (θ n) (ψ n) (hψ n)
    A T W L hT hTr' hPr' hEig hGen
  let G' := (P n : Matrix (S n × D n) (S n × D n) ℂ) * G n *
    (P n : Matrix (S n × D n) (S n × D n) ℂ).conjTranspose
  have hG' : G'.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose _ (hG n)
  let : CompactSpace (Matrix.unitaryGroup (S n) ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hnonneg := compact_variance_nonneg normalizedUnitaryHaar _
    (continuous_product_reference_gradient (p n) (hp n) (hp' n) (H n) (K n) (hK n)
      G' hG' (singleLayerCircuit (G n) (hG n) (P n) (Q n)) (θ n) (ψ n) (hψ n)
      (single_layer_circuit_hasDerivAt (G n) (hG n) (P n) (Q n) (θ n)))
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hbound

/-- Theorem 5, Eq. (C5), for finite weighted exact unitary 2-designs and actual
layered exponential circuits with nonnegative normalized mixtures (`0 ≤ p n i`,
`∑ i, p n i = 1`) of product reference measurements `H n i ⊗ K n i` (distinct from
the signed factor decompositions refuted by `e005`). -/
theorem finite_layered_reference_variance_bigO
    {S D R I J : ℕ → Type*}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)]
    [∀ n, Fintype (I n)] [∀ n, Fintype (J n)] [∀ n, Nonempty (S n × D n)]
    [∀ n, MeasurableSpace (Matrix.unitaryGroup (S n) ℂ)]
    [∀ n, BorelSpace (Matrix.unitaryGroup (S n) ℂ)]
    (hdim : ∀ n, Fintype.card (S n) = 2 ^ n)
    (weight : ∀ n, J n → ℝ) (target : ∀ n, J n → Matrix.unitaryGroup (S n) ℂ)
    (hw : ∀ n j, 0 ≤ weight n j) (hw' : ∀ n, ∑ j, weight n j = 1)
    (hm : ∀ᶠ n in Filter.atTop, MatchesSecondMoment (weight n) (target n))
    (p : ∀ n, I n → ℝ) (hp : ∀ n i, 0 ≤ p n i) (hp' : ∀ n, ∑ i, p n i = 1)
    (H : ∀ n, I n → Matrix (S n) (S n) ℂ) (hH : ∀ n i, (H n i).IsHermitian)
    (K : ∀ n, I n → Matrix (R n) (R n) ℂ) (hK : ∀ n i, (K n i).IsHermitian)
    (G : ∀ n, Matrix (S n × D n) (S n × D n) ℂ) (hG : ∀ n, (G n).IsHermitian)
    (P Q : ∀ n, Matrix.unitaryGroup (S n × D n) ℂ) (θ : ℕ → ℝ)
    (ψ : ∀ n, I n → (S n × D n) × R n → ℂ)
    (hψ : ∀ n i, ‖(WithLp.toLp 2 (ψ n i) : EuclideanSpace ℂ ((S n × D n) × R n))‖ = 1)
    (A T W L : ℝ) (hT : 0 ≤ T)
    (hscale : ∀ᶠ n in Filter.atTop,
      (∀ i, ‖(H n i).trace‖ ≤ A * (2 : ℝ)^n) ∧
      (∀ i j, ‖(H n i * H n j).trace‖ ≤ T * (2 : ℝ)^n) ∧
      (∀ i r, |(hK n i).eigenvalues r| ≤ W) ∧
      ‖(G n)^2‖ ≤ L) :
    let g := fun n v => deriv (fun t =>
      productReferenceEnsembleCost (p n) (H n) (K n) (ψ n)
        (singleLayerCircuit (G n) (hG n) (P n) (Q n) t) v) (θ n)
    (fun n => (∑ j, weight n j * (g n (target n j)) ^ 2) -
      (∑ j, weight n j * g n (target n j))^2)
      =O[Filter.atTop] (fun n : ℕ => ((2 : ℝ)^n)⁻¹) := by
  dsimp only
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨8 * W^2 * (T + A^2) * L, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hm, hscale] with n _ hm_n hs
  obtain ⟨hTr, hPr, hEig, hGen⟩ := hs
  have hTr' : ∀ i, ‖(H n i).trace‖ ≤ A * Fintype.card (S n) := by
    simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hTr
  have hPr' : ∀ i j, ‖(H n i * H n j).trace‖ ≤ T * Fintype.card (S n) := by
    simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hPr
  have hbound := finite_layered_reference_variance_dim_le (weight n) (target n) (hw n) (hw' n) hm_n
    (p n) (hp n) (hp' n) (H n) (hH n) (K n) (hK n) (G n) (hG n) (P n) (Q n) (θ n) (ψ n) (hψ n)
    A T W L hT hTr' hPr' hEig hGen
  let f : J n → ℝ := fun j =>
    deriv (fun t => productReferenceEnsembleCost (p n) (H n) (K n) (ψ n)
      (singleLayerCircuit (G n) (hG n) (P n) (Q n) t) (target n j)) (θ n)
  let mean := ∑ j, weight n j * f j
  have hnonneg : 0 ≤ (∑ j, weight n j * (f j)^2) - mean^2 := by
    have hexpand : (∑ j, weight n j * (f j - mean)^2) =
        (∑ j, weight n j * (f j)^2) - mean^2 := by
      calc
        _ = ∑ j, (weight n j * (f j)^2 - (weight n j * f j) * (2 * mean) + weight n j * mean^2) :=
          Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ j, weight n j * (f j)^2) - mean * (2 * mean) + mean^2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.sum_mul, hw' n, one_mul]
        _ = _ := by ring
    rw [← hexpand]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw n j) (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hbound

end AsymptoticTheorem5

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
