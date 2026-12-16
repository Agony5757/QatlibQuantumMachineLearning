/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTIidTail
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTMean
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTRayleighNet

@[expose] public section

/-!
# Operator concentration of the actual Haar least-squares estimate

This is the pure-state operator-norm concentration step of
[Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1),
Theorem 5, as invoked in Proposition 2.2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2).
It uses the physical Born-weighted records and a fixed finite sphere
cover. The explicit constants suffice for the order of the source's
sampling bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory InnerProductSpace
open scoped BigOperators InnerProductSpace ComplexConjugate
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (inner_euclidean_fromVec)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ}

local notation "Vec" => EuclideanSpace ℂ (Fin D)

/-- The contribution of an observed actual basis vector to the least-squares estimator. -/
def gkktSampleTerm (v : QState (Fin D)) : Vec →L[ℂ] Vec :=
  (↑((D : ℝ) + 1) : ℂ) • rankOne ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 v) -
    ContinuousLinearMap.id ℂ Vec

/-- The actual linear-inversion matrix in operator form, as a function of the observed records. -/
def gkktEstimate (r : Fin N → QState (Fin D)) : Vec →L[ℂ] Vec :=
  (↑((N : ℝ)⁻¹) : ℂ) • ∑ i : Fin N, gkktSampleTerm (r i)

/-- The actual estimator is a symmetric operator for every record. -/
theorem gkkt_estimate_symmetric (r : Fin N → QState (Fin D)) : (gkktEstimate r).IsSymmetric := by
  unfold gkktEstimate
  change (((↑((N : ℝ)⁻¹) : ℂ) • ∑ i : Fin N, gkktSampleTerm (r i) : Vec →L[ℂ] Vec) :
    Vec →ₗ[ℂ] Vec).IsSymmetric
  rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_sum]
  apply LinearMap.IsSymmetric.smul (by simp)
  apply LinearMap.isSymmetric_sum
  intro i _
  unfold gkktSampleTerm
  rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul]
  exact ((isSymmetric_rankOne_self (𝕜 := ℂ) _).smul (by simp)).sub LinearMap.IsSymmetric.id

/-- The real quadratic form of a rank-one projector is the squared inner product. -/
private theorem gkkt_rankOne_re (w x : Vec) :
    (inner ℂ (rankOne ℂ w w x) x).re = ‖inner ℂ w x‖ ^ 2 := by
  rw [inner_left_rankOne_apply, ← inner_conj_symm (𝕜 := ℂ) x w]
  change (conj (inner ℂ w x) * inner ℂ w x).re = _
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The Rayleigh test of the actual estimation error is exactly the sample mean of the centered
physical test. -/
theorem gkkt_estimate_error_quadratic (k : Fin D) (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (r : Fin N → QState (Fin D)) (hN : 0 < N)
    (x : Vec) (hx : ‖x‖ = 1) :
    let z := WithLp.ofLp x
    (inner ℂ ((gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)) x) x).re =
      (N : ℝ)⁻¹ * ∑ i : Fin N, gkktCenteredQform ψ z (r i) := by
  intro z
  have hz : Normalized z := by
    change (∑ i, ‖x i‖ ^ 2) = 1
    rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
  have hinner (v : QState (Fin D)) :
      inner ℂ (WithLp.toLp 2 v) x = Qatlib.Foundations.PureStateMath.Inner v z :=
    inner_euclidean_fromVec v z
  have hscale (c : ℝ) (w : Vec) :
      (inner ℂ ((c : ℂ) • w) x).re = c * (inner ℂ w x).re := by
    rw [inner_smul_left]
    change (conj (c : ℂ) * inner ℂ w x).re = _
    rw [Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hterm (v : QState (Fin D)) :
      (inner ℂ (gkktSampleTerm v x) x).re = gkktTestQform z v - 1 := by
    rw [gkktSampleTerm, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      Complex.sub_re, hscale, gkkt_rankOne_re, hinner, inner_self_eq_norm_sq_to_K, hx]
    norm_num [gkktTestQform, gkktOverlap]
  have htarget :
      (inner ℂ (rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ) x) x).re =
        gkktOverlap ψ z := by
    rw [gkkt_rankOne_re, gkktOverlap]
    rw [← inner_euclidean_fromVec z ψ]
    exact congrArg (fun r : ℝ => r ^ 2) ((norm_inner_symm (𝕜 := ℂ) _ _))
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hmean := gkkt_haar_test_qform_mean k ψ z hψ hz
  rw [sub_apply, inner_sub_left, Complex.sub_re, htarget, gkktEstimate, smul_apply, hscale,
    sum_apply, sum_inner, Complex.re_sum]
  simp_rw [hterm, gkktCenteredQform, hmean, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]
  ring

/-- The actual Haar least-squares estimator obeys an operator-norm failure bound of
exponential form in the dimension and number of independent physical samples. -/
theorem gkkt_haar_operator_failure_tail (k : Fin D) (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (hN : 0 < N) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    (Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)).real
      {r : Fin N → QState (Fin D) |
        τ < ‖gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)‖} ≤
      (17 : ℝ) ^ (2 * D) * (2 * Real.exp (-((N : ℝ) * τ ^ 2 / 2048))) := by
  classical
  obtain ⟨cover, hunit, hcover, hcard⟩ :=
    Qatlib.Papers.DissipCTT11.MainResults.PureNets.finiteCover D (1 / 4) (by norm_num)
  let μ := gkktHaarMeasurementLaw ψ
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  let ν := Measure.pi (fun _ : Fin N => μ)
  let E (r : Fin N → QState (Fin D)) :=
    gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)
  let B (x : Vec) := {r : Fin N → QState (Fin D) | (N : ℝ) * (τ / 2) ≤
    |∑ i : Fin N, gkktCenteredQform ψ (WithLp.ofLp x) (r i)|}
  have hcontain : {r | τ < ‖E r‖} ⊆ ⋃ x ∈ cover, B x := by
    intro r hr
    by_contra hn
    have hbound (x : Vec) (hm : x ∈ cover) : |(inner ℂ (E r x) x).re| ≤ τ / 2 := by
      rw [show (inner ℂ (E r x) x).re = _ from
        gkkt_estimate_error_quadratic k ψ hψ r hN x (hunit x hm)]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
      by_contra hn'
      apply hn
      apply Set.mem_iUnion₂.mpr
      refine ⟨x, hm, ?_⟩
      change (N : ℝ) * (τ / 2) ≤ |∑ i : Fin N, gkktCenteredQform ψ (WithLp.ofLp x) (r i)|
      have hd : (0 : ℝ) < N := by exact_mod_cast hN
      rw [inv_mul_eq_div] at hn'
      simpa only [mul_comm (τ / 2) (N : ℝ)] using
        ((lt_div_iff₀ hd).mp (lt_of_not_ge hn')).le
    have hs : (E r).IsSymmetric :=
      (gkkt_estimate_symmetric r).sub (isSymmetric_rankOne_self (𝕜 := ℂ) _)
    have hc := gkkt_norm_le_of_quarter_net (E r) hs cover hunit hcover (τ / 2) (by positivity) hbound
    exact (not_lt_of_ge (by linarith : ‖E r‖ ≤ τ)) hr
  have hprob (x : Vec) (hx : x ∈ cover) :
      ν.real (B x) ≤ 2 * Real.exp (-((N : ℝ) * τ ^ 2 / 2048)) := by
    have hx1 : Normalized (WithLp.ofLp x) := by
      change (∑ i, ‖x i‖ ^ 2) = 1
      rw [← EuclideanSpace.norm_sq_eq, hunit x hx, one_pow]
    have h := gkkt_haar_iid_fixed_direction_tail k ψ (WithLp.ofLp x) hψ hx1 N
      (τ := τ / 2) (by positivity) (by linarith)
    rw [show (N : ℝ) * (τ / 2) ^ 2 / 512 = (N : ℝ) * τ ^ 2 / 2048 by ring] at h
    exact h
  calc
    _ ≤ ν.real (⋃ x ∈ cover, B x) := measureReal_mono hcontain (measure_ne_top ν _)
    _ ≤ ∑ x ∈ cover, ν.real (B x) := measureReal_biUnion_finset_le cover B
    _ ≤ ∑ _x ∈ cover, 2 * Real.exp (-((N : ℝ) * τ ^ 2 / 2048)) := Finset.sum_le_sum hprob
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (cover.card : ℝ) ≤ 17 ^ (2 * D) := by
        simpa only [show (1 : ℝ) + 4 / (1 / 4 : ℝ) = 17 by norm_num] using hcard
      exact mul_le_mul_of_nonneg_right hc (by positivity)

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
