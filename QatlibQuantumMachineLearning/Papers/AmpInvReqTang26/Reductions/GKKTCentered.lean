/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTBornMoments
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTFactorialMGF

@[expose] public section

/-!
# Centering the actual Haar quadratic-form statistic

The observable used by [Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1),
Lemma 4, evaluates a retained basis vector in a fixed test direction.
Subtracting the experiment's expectation cancels the deterministic
identity contribution. Its centered absolute moments have universal
factorial bounds, even though the individual outcomes' maximum
depends on dimension.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal Matrix
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

local instance centeredMatrixMeasurable (m n : Type*) [Fintype m] [Fintype n] :
    MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A raw Haar Born overlap against any normalized test vector is almost surely at most one. -/
theorem gkkt_haar_born_overlap_ae_le_one (k : I) (ψ z : QState I) (hz : Normalized z) :
    ∀ᵐ v ∂gkktHaarMeasurementLaw ψ, gkktOverlap z v ≤ 1 := by
  have hraw : ∀ᵐ v ∂gkktHaarVectorLaw k, gkktOverlap z v ≤ 1 := by
    rw [gkktHaarVectorLaw, ae_map_iff (gkkt_haar_basis_vector_measurable k).aemeasurable
      (measurableSet_le (gkkt_overlap_continuous z).measurable measurable_const)]
    refine Filter.Eventually.of_forall (fun V => ?_)
    have hprob : gkktOverlap z (gkktHaarBasisVector V k) =
        BornProb (ApplyGate (V : Matrix I I ℂ) z) k := by
      simp [gkktOverlap, gkktHaarBasisVector, Qatlib.Foundations.PureStateMath.Inner,
        ApplyGate, Matrix.mulVec, BornProb, dotProduct]
    have hn := normalized_applyGate V.property hz
    change (∑ j : I, BornProb (ApplyGate (V : Matrix I I ℂ) z) j) = 1 at hn
    rw [hprob, ← hn]
    exact Finset.single_le_sum (fun j _ => bornProb_nonneg _ j) (Finset.mem_univ k)
  rw [gkkt_haar_measurement_weighted ψ k]
  exact Measure.ae_smul_measure
    (hraw.filter_mono (Measure.ae_mono' (withDensity_absolutelyContinuous _ _))) _

omit [DecidableEq I] in
/-- The test statistic before subtracting the identity contribution. -/
def gkktTestQform (z v : QState I) : ℝ :=
  ((Fintype.card I : ℝ) + 1) * gkktOverlap z v

/-- The physically sampled statistic centered at its actual mean. -/
def gkktCenteredQform (ψ z v : QState I) : ℝ :=
  gkktTestQform z v - ∫ u, gkktTestQform z u ∂gkktHaarMeasurementLaw ψ

/-- Every nonnegative integral power of the uncentered test statistic is integrable. -/
theorem gkkt_haar_qform_pow_integrable (k : I) (ψ z : QState I)
    (hψ : Normalized ψ) (hz : Normalized z) (p : ℕ) :
    Integrable (fun v => gkktTestQform z v ^ p) (gkktHaarMeasurementLaw ψ) := by
  let : IsProbabilityMeasure (gkktHaarMeasurementLaw ψ) := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  have hc : Continuous (fun v => gkktTestQform z v ^ p) :=
    ((gkkt_overlap_continuous z).const_mul _).pow p
  refine Integrable.of_bound hc.aestronglyMeasurable (((Fintype.card I : ℝ) + 1) ^ p) ?_
  filter_upwards [gkkt_haar_born_overlap_ae_le_one k ψ z hz] with v hv
  rw [Real.norm_of_nonneg (by unfold gkktTestQform gkktOverlap; positivity)]
  apply pow_le_pow_left₀ (by unfold gkktTestQform gkktOverlap; positivity)
  exact mul_le_of_le_one_right (by positivity) hv

/-- The raw statistic has p-th moment at most 2^p (p+1)!, uniformly in the dimension. -/
theorem gkkt_haar_qform_moment (k : I) (ψ z : QState I)
    (hψ : Normalized ψ) (hz : Normalized z) (p : ℕ) :
    (∫ v, gkktTestQform z v ^ p ∂gkktHaarMeasurementLaw ψ) ≤
      (2 : ℝ) ^ p * (p + 1).factorial := by
  let : Nonempty I := ⟨k⟩
  have hdim : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  let μ := gkktHaarMeasurementLaw ψ
  let a := gkktOverlap z
  have hi : Integrable (fun v => ((Fintype.card I : ℝ) * a v) ^ p) μ := by
    let : IsProbabilityMeasure μ := ⟨gkkt_haar_measurement_univ ψ hψ⟩
    have hc : Continuous (fun v => ((Fintype.card I : ℝ) * a v) ^ p) :=
      ((gkkt_overlap_continuous z).const_mul _).pow p
    refine Integrable.of_bound hc.aestronglyMeasurable ((Fintype.card I : ℝ) ^ p) ?_
    filter_upwards [gkkt_haar_born_overlap_ae_le_one k ψ z hz] with v hv
    rw [Real.norm_of_nonneg (by dsimp [a, gkktOverlap]; positivity)]
    exact pow_le_pow_left₀ (by dsimp [a, gkktOverlap]; positivity)
      (mul_le_of_le_one_right (by positivity) hv) _
  have hle (v : QState I) : gkktTestQform z v ≤ 2 * ((Fintype.card I : ℝ) * a v) := by
    unfold gkktTestQform
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  calc
    _ ≤ ∫ v, (2 * ((Fintype.card I : ℝ) * a v)) ^ p ∂μ := by
      apply integral_mono (gkkt_haar_qform_pow_integrable k ψ z hψ hz p)
      · simpa only [mul_pow] using hi.const_mul ((2 : ℝ) ^ p)
      · intro v
        exact pow_le_pow_left₀ (by unfold gkktTestQform gkktOverlap; positivity) (hle v) _
    _ ≤ _ := by
      simp_rw [mul_pow (2 : ℝ) ((Fintype.card I : ℝ) * a _), integral_const_mul]
      exact mul_le_mul_of_nonneg_left (gkkt_haar_born_scaled_moment k ψ z hψ hz p) (by positivity)

/-- Centering the physical statistic gives a mean zero random variable. -/
theorem gkkt_haar_centered_mean_zero (k : I) (ψ z : QState I)
    (hψ : Normalized ψ) (hz : Normalized z) :
    (∫ v, gkktCenteredQform ψ z v ∂gkktHaarMeasurementLaw ψ) = 0 := by
  let : IsProbabilityMeasure (gkktHaarMeasurementLaw ψ) := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  have h := gkkt_haar_qform_pow_integrable k ψ z hψ hz 1
  have hi : Integrable (gkktTestQform z) (gkktHaarMeasurementLaw ψ) := by simpa using h
  simp [gkktCenteredQform, integral_sub hi (integrable_const _)]

/-- The positive statistics’ integrability and bounds give the centered powers integrability. -/
theorem gkkt_haar_centered_pow_integrable (k : I) (ψ z : QState I)
    (hψ : Normalized ψ) (hz : Normalized z) (p : ℕ) :
    Integrable (fun v => gkktCenteredQform ψ z v ^ p) (gkktHaarMeasurementLaw ψ) := by
  let μ := gkktHaarMeasurementLaw ψ
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  let a := ∫ v, gkktTestQform z v ∂μ
  have hc : Continuous (fun v => gkktCenteredQform ψ z v ^ p) :=
    (((gkkt_overlap_continuous z).const_mul _).sub continuous_const).pow p
  refine Integrable.of_bound hc.aestronglyMeasurable (((Fintype.card I : ℝ) + 1 + |a|) ^ p) ?_
  filter_upwards [gkkt_haar_born_overlap_ae_le_one k ψ z hz] with v hv
  change ‖(gkktTestQform z v - a) ^ p‖ ≤ _
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hq : 0 ≤ gkktTestQform z v := by unfold gkktTestQform gkktOverlap; positivity
  have hle : gkktTestQform z v ≤ (Fintype.card I : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) hv
  exact (norm_sub_le _ _).trans (by
    rw [Real.norm_of_nonneg hq, Real.norm_eq_abs a]
    linarith)

/-- The actual centered quadratic-form statistic has uniform factorial moments with scale eight. -/
theorem gkkt_haar_centered_moment (k : I) (ψ z : QState I)
    (hψ : Normalized ψ) (hz : Normalized z) (p : ℕ) :
    (∫ v, |gkktCenteredQform ψ z v| ^ p ∂gkktHaarMeasurementLaw ψ) ≤
      (8 : ℝ) ^ p * p.factorial := by
  let μ := gkktHaarMeasurementLaw ψ
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  by_cases hp : p = 0
  · subst p
    change (∫ v, |gkktCenteredQform ψ z v| ^ 0 ∂μ) ≤ _
    norm_num
  let q := gkktTestQform z
  let a := ∫ v, q v ∂μ
  have hq0 (v : QState I) : 0 ≤ q v := by dsimp [q, gkktTestQform, gkktOverlap]; positivity
  have ha0 : 0 ≤ a := integral_nonneg hq0
  have ha4 : a ≤ 4 := by
    have h := gkkt_haar_qform_moment k ψ z hψ hz 1
    norm_num at h
    exact h
  have hpow2fac : (2 : ℝ) ^ p ≤ ↑(p + 1).factorial := by
    have hf := @Nat.factorial_mul_pow_le_factorial 1 p
    rw [Nat.factorial_one, one_mul, show (1 : ℕ) + 1 = 2 from rfl, Nat.add_comm 1 p] at hf
    exact_mod_cast hf
  have habs (v : QState I) : |q v - a| ^ p ≤ q v ^ p + a ^ p := by
    by_cases hv : a ≤ q v
    · rw [abs_of_nonneg (sub_nonneg.mpr hv)]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr hv) (sub_le_self _ ha0) _).trans
        (le_add_of_nonneg_right (pow_nonneg ha0 _))
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hv)), neg_sub]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge hv)) (sub_le_self _ (hq0 v)) _).trans
        (le_add_of_nonneg_left (pow_nonneg (hq0 v) _))
  have hseq (n : ℕ) : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih =>
        rw [pow_succ]
        omega
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcoef : (2 : ℝ) * 2 ^ p * ((p : ℝ) + 1) ≤ (8 : ℝ) ^ p := by
    have hcast : (p : ℝ) + 1 ≤ (2 : ℝ) ^ p := by exact_mod_cast hseq p
    calc
      _ ≤ (2 : ℝ) * 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hcast (by positivity)
      _ ≤ (2 : ℝ) ^ p * 2 ^ p * 2 ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo (by positivity)) (by positivity)
      _ = _ := by rw [show (8 : ℝ) = 2 * 2 * 2 by norm_num, mul_pow, mul_pow]
  change (∫ v, |q v - a| ^ p ∂μ) ≤ _
  calc
    _ ≤ ∫ v, q v ^ p + a ^ p ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => pow_nonneg (abs_nonneg _) _))
        ((gkkt_haar_qform_pow_integrable k ψ z hψ hz p).add (integrable_const _))
        (Filter.Eventually.of_forall habs)
    _ ≤ (2 : ℝ) ^ p * (p + 1).factorial + (4 : ℝ) ^ p := by
      rw [integral_add (gkkt_haar_qform_pow_integrable k ψ z hψ hz p) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      exact add_le_add (gkkt_haar_qform_moment k ψ z hψ hz p)
        (pow_le_pow_left₀ ha0 ha4 _)
    _ ≤ _ := by
      have h4p : (4 : ℝ) ^ p ≤ (2 : ℝ) ^ p * (p + 1).factorial := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        exact mul_le_mul_of_nonneg_left hpow2fac (by positivity)
      have h' := add_le_add (le_refl ((2 : ℝ) ^ p * (p + 1).factorial)) h4p
      refine h'.trans ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc
        _ = ((2 : ℝ) * 2 ^ p * ((p : ℝ) + 1)) * p.factorial := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- A fixed test direction for the real Born-weighted Haar measurements has a centered
exponential moment bounded by exp(128 t²) for |t|≤1/16. -/
theorem gkkt_haar_centered_mgf (k : I) (ψ z : QState I)
    (hψ : Normalized ψ) (hz : Normalized z) {t : ℝ} (ht : |t| ≤ 1 / 16) :
    mgf (gkktCenteredQform ψ z) (gkktHaarMeasurementLaw ψ) t ≤ Real.exp (128 * t ^ 2) := by
  let : IsProbabilityMeasure (gkktHaarMeasurementLaw ψ) := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  have ht' : |t| * 8 ≤ (1 : ℝ) / 2 := by linarith
  have h := gkkt_mgf_of_factorial_moments (gkkt_haar_centered_pow_integrable k ψ z hψ hz)
    (gkkt_haar_centered_mean_zero k ψ z hψ hz) (by norm_num : (0 : ℝ) ≤ 8)
    (gkkt_haar_centered_moment k ψ z hψ hz) ht'
  norm_num at h
  exact h

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
