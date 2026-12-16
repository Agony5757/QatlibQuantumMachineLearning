/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.HaarRadialTransfer
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.OccupationGaussian
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Product moments for the genuine complex Haar sphere

The lower bound in [PurifyLearn24], Eq. (C20), uses the same Haar vector
in every overlap. The product of the linear forms has an occupation
norm floor, and independent Gaussian coordinates compute that norm.
The radial moment removes the Gaussian radius from the integral.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix WithLp
open Qatlib.Concepts.BosonFock.BosonOperators
open Qatlib.Papers.AmpInvReqTang26.Reductions
open Qatlib.Foundations.ProbabilityCore.Concentration.ComplexShift
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

private theorem occ_density_factor {m : ℕ} (z : Fin m → ℂ) :
    occGaussian m z = (Real.pi⁻¹) ^ m * Real.exp (-(∑ i, ‖z i‖ ^ 2)) := by
  simp only [occGaussian, density, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib, Complex.normSq_eq_norm_sq]

private theorem occ_euclidean_norm {m p : ℕ} (k : Fin m) (v : Occupation m p → ℂ)
    (hc : Continuous (fun z : Fin m → ℂ => ‖occEvaluate z v‖ ^ 2)) :
    (∫ z : EuclideanSpace ℂ (Fin m), ‖occEvaluate (WithLp.ofLp z) v‖ ^ 2 * Real.exp (-(‖z‖ ^ 2))) =
      (∑ s, ‖v s‖ ^ 2) * ∫ z : EuclideanSpace ℂ (Fin m), Real.exp (-(‖z‖ ^ 2)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℂ)).symm
  let μ : Measure (EuclideanSpace ℂ (Fin m)) := volume
  let ν : Measure (EuclideanSpace ℂ (Fin m)) := (volume : Measure (Fin m → ℂ)).map e
  let : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map _
  have hvol := isAddLeftInvariant_eq_smul ν μ
  have hs : (0 : ℝ) < (addHaarScalarFactor ν μ : ℝ) :=
    NNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ)
  let f (z : EuclideanSpace ℂ (Fin m)) := ‖occEvaluate (WithLp.ofLp z) v‖ ^ 2 * Real.exp (-(‖z‖ ^ 2))
  have hf : Continuous f := (hc.comp e.symm.continuous).mul (by fun_prop)
  have he : (∫ z, f z ∂ν) =
      ∫ z : Fin m → ℂ, ‖occEvaluate z v‖ ^ 2 * Real.exp (-(∑ i, ‖z i‖ ^ 2)) := by
    change (∫ z, f z ∂Measure.map e volume) = _
    rw [integral_map_of_stronglyMeasurable e.continuous.measurable hf.stronglyMeasurable]
    simp only [f, EuclideanSpace.norm_sq_eq]
    rfl
  have hmass : (∫ z : EuclideanSpace ℂ (Fin m), Real.exp (-(‖z‖ ^ 2)) ∂ν) = Real.pi ^ m := by
    have hc' : Continuous (fun z : EuclideanSpace ℂ (Fin m) => Real.exp (-(‖z‖ ^ 2))) := by fun_prop
    change (∫ z : EuclideanSpace ℂ (Fin m), Real.exp (-(‖z‖ ^ 2)) ∂Measure.map e volume) = _
    rw [integral_map_of_stronglyMeasurable e.continuous.measurable hc'.stronglyMeasurable]
    simp only [EuclideanSpace.norm_sq_eq]
    change (∫ z : Fin m → ℂ, Real.exp (-(∑ i, ‖z i‖ ^ 2))) = _
    simpa only [Nat.mul_zero, pow_zero, one_mul,
      Nat.factorial_zero, Nat.cast_one, mul_one, Fintype.card_fin] using
      (gkkt_product_gaussian_coordinate_moment k 0)
  have hgamma := occ_gauss_norm v
  simp_rw [occ_density_factor, ← mul_left_comm ((Real.pi⁻¹) ^ m), integral_const_mul] at hgamma
  have hπ : (Real.pi ^ m) ≠ 0 := by positivity
  rw [inv_pow, ← he] at hgamma
  have hnorm : (∫ z, f z ∂ν) = Real.pi ^ m * ∑ s, ‖v s‖ ^ 2 := by
    calc
      _ = Real.pi ^ m * ((Real.pi ^ m)⁻¹ * ∫ z, f z ∂ν) := by
        rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
      _ = _ := by rw [hgamma]
  rw [hvol, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at hnorm hmass
  apply mul_left_cancel₀ hs.ne'
  change (addHaarScalarFactor ν μ : ℝ) * (∫ z, f z ∂μ) =
    (addHaarScalarFactor ν μ : ℝ) *
      ((∑ s, ‖v s‖ ^ 2) * ∫ z : EuclideanSpace ℂ (Fin m), Real.exp (-(‖z‖ ^ 2)) ∂μ)
  rw [hnorm, mul_left_comm, hmass, mul_comm]

/-- Every product of squared overlaps with a shared Haar vector has at
least the factorial sphere coefficient times the product of input squared
norms. The factors may be arbitrary, repeated, or zero. -/
theorem haar_product_moment {m p : ℕ} (k : Fin m) (u : Fin p → Fin m → ℂ) :
    ((m - 1).factorial : ℝ) / ((m - 1 + p).factorial : ℝ) *
      (∏ j, ∑ i, ‖u j i‖ ^ 2) ≤
        ∫ z, ∏ j, ‖∑ i, u j i * z i‖ ^ 2 ∂gkktHaarVectorLaw k := by
  let l (j : Fin p) (z : Fin m → ℂ) := ∑ i, u j i * z i
  let f (z : Fin m → ℂ) := ∏ j, ‖l j z‖ ^ 2
  have hl (j : Fin p) : Continuous (l j) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hf : Continuous f := continuous_finsetProd _ fun j _ => (hl j).norm.pow 2
  have hscale (r : ℝ) (hr : 0 ≤ r) (z : Fin m → ℂ) :
      f ((r : ℂ) • z) = r ^ (2 * p) * f z := by
    have he (j : Fin p) : l j ((r : ℂ) • z) = (r : ℂ) * l j z := by
      simp only [l, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [f, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  let C := ∏ j, (∑ i, ‖u j i‖) ^ 2
  have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hbound (x : EuclideanSpace ℂ (Fin m)) : |f (WithLp.ofLp x)| ≤ C * ‖x‖ ^ (2 * p) := by
    have hnorm (j : Fin p) : ‖l j (WithLp.ofLp x)‖ ≤ (∑ i, ‖u j i‖) * ‖x‖ := by
      apply (norm_sum_le _ _).trans
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _), pow_mul]
    change (∏ j, ‖l j (WithLp.ofLp x)‖ ^ 2) ≤ C * (‖x‖ ^ 2) ^ p
    have hexp : (∏ _ : Fin p, ‖x‖ ^ 2) = (‖x‖ ^ 2) ^ p := by simp
    dsimp only [C]
    rw [← hexp, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm j) 2)
  have hpoly (z : Fin m → ℂ) : ‖occEvaluate z (productCreation m p u)‖ ^ 2 = f z := by
    rw [product_eval]
    simp only [f, l, norm_prod, ← Finset.prod_pow]
  have hvol := occ_euclidean_norm k (productCreation m p u) (by simpa only [hpoly] using hf)
  simp_rw [hpoly] at hvol
  rw [haar_radial_transfer k p f hf hscale C hC hbound] at hvol
  let : Nonempty (Fin m) := ⟨k⟩
  let d := m - 1
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) = 2 * (d + 1) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin]
    exact congrArg (2 * ·) (Nat.sub_add_cancel (Fin.pos k)).symm
  let c := (d + 1 : ℝ) * (volume : Measure (EuclideanSpace ℂ (Fin m))).real (Metric.ball 0 1)
  have hc : 0 < c := by
    apply mul_pos (by positivity)
    apply ENNReal.toReal_pos
    · exact (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℂ (Fin m))) 0 zero_lt_one).ne'
    · exact measure_ball_lt_top.ne
  have hG : (∫ z : EuclideanSpace ℂ (Fin m), Real.exp (-(‖z‖ ^ 2))) = c * d.factorial := by
    simpa only [Nat.mul_zero, pow_zero, one_mul, Nat.add_zero] using
      gkkt_radial_gaussian_moment (volume : Measure (EuclideanSpace ℂ (Fin m))) d 0 hdim
  rw [hG, gkkt_radial_gaussian_moment volume d p hdim] at hvol
  have hmean : (∫ z, f z ∂gkktHaarVectorLaw k) =
      ((d.factorial : ℝ) / ((d + p).factorial : ℝ)) * ∑ s, ‖productCreation m p u s‖ ^ 2 := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (by positivity)).mpr
    apply mul_left_cancel₀ hc.ne'
    linear_combination hvol
  change _ ≤ ∫ z, f z ∂gkktHaarVectorLaw k
  rw [hmean]
  exact mul_le_mul_of_nonneg_left (prod_mode_lower m p u) (by positivity)

end Qatlib.Papers.PurifyLearn24.MainResults
