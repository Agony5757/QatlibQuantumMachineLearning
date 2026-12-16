/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTColumnMoment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-!
# Subgaussian tests of the orthogonal Haar columns

For the columns of [Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
Eq. (26), the true Haar sign symmetry removes the odd moments. The even
moments yield a subgaussian bound for each fixed tested column.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Matrix InnerProductSpace Submodule
open scoped InnerProductSpace Matrix
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Even Gaussian-scale moments control the moment generating function of a real
observation with symmetric exponential integrals. -/
theorem hkot_mgf_of_even_moments (X : Ω → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hi : ∀ p : ℕ, Integrable (fun z => X z ^ (2 * p)) μ)
    (hM : ∀ p : ℕ, (∫ z, X z ^ (2 * p) ∂μ) ≤ σ ^ p * p.factorial)
    (he : ∀ s : ℝ, Integrable (fun z => Real.exp (s * X z)) μ)
    (hs : ∀ s : ℝ, mgf X μ (-s) = mgf X μ s) (t : ℝ) :
    mgf X μ t ≤ Real.exp (σ * t ^ 2) := by
  let F (p : ℕ) (z : Ω) := (t * X z) ^ (2 * p) / ((2 * p).factorial : ℝ)
  let r := σ * t ^ 2
  have hr : 0 ≤ r := mul_nonneg hσ (sq_nonneg t)
  have hFi (p : ℕ) : Integrable (F p) μ := by
    simp only [F, mul_pow, div_eq_mul_inv]
    exact ((hi p).const_mul _).mul_const _
  have hFnonneg (p : ℕ) (z : Ω) : 0 ≤ F p z :=
    div_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _) (by positivity)
  have hFn (p : ℕ) : (∫ z, ‖F p z‖ ∂μ) ≤ r ^ p / (p.factorial : ℝ) := by
    simp_rw [Real.norm_of_nonneg (hFnonneg p _)]
    have hscale : ∀ z : Ω, F p z =
        (t ^ (2 * p) / ((2 * p).factorial : ℝ)) * X z ^ (2 * p) := by
      intro z
      dsimp only [F]
      rw [mul_pow]
      ring
    simp_rw [hscale, integral_const_mul]
    have hfac : (p.factorial : ℝ) * p.factorial ≤ (2 * p).factorial := by
      exact_mod_cast (show p.factorial * p.factorial ≤ (2 * p).factorial by
        rw [two_mul]
        exact Nat.le_of_dvd (by positivity) (Nat.factorial_mul_factorial_dvd_factorial_add p p))
    have hratio : (p.factorial : ℝ) / (2 * p).factorial ≤ 1 / p.factorial := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa only [one_mul] using hfac
    calc
      _ ≤ (t ^ (2 * p) / ((2 * p).factorial : ℝ)) * (σ ^ p * p.factorial) :=
        mul_le_mul_of_nonneg_left (hM p)
          (div_nonneg (Even.pow_nonneg ⟨p, by omega⟩ _) (by positivity))
      _ = r ^ p * ((p.factorial : ℝ) / (2 * p).factorial) := by
        rw [show r ^ p = σ ^ p * t ^ (2 * p) by rw [mul_pow, pow_mul]]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hratio (pow_nonneg hr p)).trans_eq (by ring)
  have hexps : HasSum (fun p : ℕ => r ^ p / (p.factorial : ℝ)) (Real.exp r) := by
    simpa only [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp r)
  have hsumNorm : Summable (fun p : ℕ => ∫ z, ‖F p z‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun p => integral_nonneg (fun z => norm_nonneg (F p z))) hFn hexps.summable
  have hsum : Summable (fun p : ℕ => ∫ z, F p z ∂μ) := by
    simpa only [Real.norm_of_nonneg (hFnonneg _ _)] using hsumNorm
  have hcosh (z : Ω) : Real.cosh (t * X z) = ∑' p, F p z := Real.cosh_eq_tsum _
  have hEq : mgf X μ t = ∫ z, Real.cosh (t * X z) ∂μ := by
    simp_rw [Real.cosh_eq, ← neg_mul, div_eq_mul_inv]
    rw [integral_mul_const, integral_add (he t) (he (-t))]
    change mgf X μ t = (mgf X μ t + mgf X μ (-t)) * (2 : ℝ)⁻¹
    rw [hs t]
    ring
  rw [hEq]
  simp_rw [hcosh]
  rw [← integral_tsum_of_summable_integral_norm hFi hsumNorm]
  exact (hsum.tsum_le_tsum (fun p => by
    simpa only [Real.norm_of_nonneg (hFnonneg p _)] using hFn p) hexps.summable).trans_eq
    hexps.tsum_eq

variable {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Coord" => EuclideanSpace ℂ J

/-- The signed real part of one column contribution to a fixed matrix test. -/
def hkotColumnTest (ψ : QState (Fin D))
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] Coord)
    (x : Vec) (u : ℂ) (z : QState J) : ℝ :=
  (u * inner ℂ x (WithLp.toLp 2 (hkotDirectionIn ψ e z) : Vec)).re

omit [DecidableEq J] in
/-- The fixed-column real test is continuous. -/
theorem hkot_column_test_continuous (ψ : QState (Fin D))
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] Coord) (x : Vec) (u : ℂ) :
    Continuous (hkotColumnTest ψ e x u) := by
  have hcoord : Continuous (fun z : QState J => (WithLp.toLp 2 z : Coord)) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => ℂ)).symm.continuous
  have hambient : Continuous (fun z : QState J => (WithLp.toLp 2 (hkotDirectionIn ψ e z) : Vec)) :=
    continuous_subtype_val.comp (e.symm.continuous.comp hcoord)
  exact Complex.continuous_re.comp
    ((continuous_const (y := u)).mul ((continuous_const (y := x)).inner hambient))

omit [DecidableEq J] in
/-- Changing the sign of the orthogonal noise changes the sign of the scalar test. -/
theorem hkot_column_test_neg (ψ : QState (Fin D))
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] Coord)
    (x : Vec) (u : ℂ) (z : QState J) :
    hkotColumnTest ψ e x u (-z) = -hkotColumnTest ψ e x u z := by
  have hneg : (WithLp.toLp 2 (-z) : Coord) = -(WithLp.toLp 2 z : Coord) := rfl
  change (u * inner ℂ x ((e.symm (WithLp.toLp 2 (-z))) : Vec)).re =
    -(u * inner ℂ x ((e.symm (WithLp.toLp 2 z)) : Vec)).re
  rw [hneg, map_neg, Submodule.coe_neg, inner_neg_right, mul_neg, Complex.neg_re]

/-- The unweighted Haar sphere law is preserved by multiplying every coordinate by minus one. -/
theorem hkot_haar_vector_sign (l : J) :
    (gkktHaarVectorLaw l).map (fun z : QState J => -z) = gkktHaarVectorLaw l := by
  have h := gkkt_haar_vector_rotation (-(1 : Matrix.unitaryGroup J ℂ)) l
  have hgate : ApplyGate (↑(-(1 : Matrix.unitaryGroup J ℂ)) : Matrix J J ℂ)ᴴ =
      fun z : QState J => -z := by
    funext z
    simp [ApplyGate, Unitary.coe_neg, Matrix.conjTranspose_neg, Matrix.neg_mulVec]
  rwa [hgate] at h

/-- The real tested contribution of a true orthogonal Haar column has an all-real MGF bound
with variance scale equal to the squared coefficient divided by the orthogonal dimension. -/
theorem hkot_orthogonal_column_mgf (l : J) (ψ : QState (Fin D))
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] Coord)
    (x : Vec) (hx : ‖x‖ ≤ 1) (u : ℂ) (t : ℝ) :
    let X := hkotColumnTest ψ e x u
    let μ := gkktHaarVectorLaw l
    Integrable (fun z => Real.exp (t * X z)) μ ∧
      mgf X μ t ≤ Real.exp ((‖u‖ ^ 2 / (Fintype.card J : ℝ)) * t ^ 2) := by
  intro X μ
  have hc : Continuous X := hkot_column_test_continuous ψ e x u
  have he (s : ℝ) : Integrable (fun z => Real.exp (s * X z)) μ :=
    hkot_haar_continuous_integrable l (Real.continuous_exp.comp (continuous_const.mul hc))
  have hi (p : ℕ) : Integrable (fun z => X z ^ (2 * p)) μ :=
    hkot_haar_continuous_integrable l (hc.pow _)
  have hs (s : ℝ) : mgf X μ (-s) = mgf X μ s := by
    have h := integral_map_of_stronglyMeasurable (μ := μ)
      (f := fun z => Real.exp (s * X z)) (continuous_neg.measurable)
      (Real.continuous_exp.comp (continuous_const.mul hc)).stronglyMeasurable
    rw [hkot_haar_vector_sign l] at h
    simp_rw [show ∀ z, X (-z) = -X z from hkot_column_test_neg ψ e x u, mul_neg, ← neg_mul] at h
    exact h.symm
  exact ⟨he t, hkot_mgf_of_even_moments X _ (by positivity) hi
    (hkot_orthogonal_column_even_moment l ψ e x hx u) he hs t⟩

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
