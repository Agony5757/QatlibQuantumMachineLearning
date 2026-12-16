/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.GaussianMonomial
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.OccupationPolynomial
public import Qatlib.Papers.AmpInvReqTang26.Reductions.GKKTHaarGaussian
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Occupation inner products under actual product Gaussian integration

The normalization of the monomials from [PurifyLearn24], Eq. (C20),
makes their product-Gaussian Gram matrix the identity. This gives the
squared polynomial norm by integrating the squared modulus.
-/

set_option autoImplicit false

open MeasureTheory ComplexConjugate
open Qatlib.Concepts.BosonFock.BosonOperators
open Qatlib.Foundations.ProbabilityCore.Concentration.ComplexShift
open Qatlib.Papers.AmpInvReqTang26.Reductions
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

private noncomputable def gaussFactor (a b : ℕ) (z : ℂ) : ℂ :=
  conj (z ^ a / (Real.sqrt (a.factorial : ℝ) : ℂ)) *
    (z ^ b / (Real.sqrt (b.factorial : ℝ) : ℂ)) * (density z : ℂ)

private theorem gauss_factor_rewrite (a b : ℕ) (z : ℂ) :
    gaussFactor a b z =
      ((Real.sqrt (a.factorial : ℝ) : ℂ) * (Real.sqrt (b.factorial : ℝ) : ℂ))⁻¹ *
        (conj (z ^ a) * z ^ b * (density z : ℂ)) := by
  rw [gaussFactor, map_div₀, Complex.conj_ofReal, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

private theorem gauss_factor_moment (a b : ℕ) :
    (∫ z : ℂ, gaussFactor a b z) = if a = b then 1 else 0 := by
  simp_rw [gauss_factor_rewrite, integral_const_mul, gaussian_monomial]
  split
  · next he =>
    subst b
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast,
      inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero a))]
  · rw [mul_zero]

private theorem gauss_factor_int (a b : ℕ) : Integrable (gaussFactor a b) := by
  rw [show gaussFactor a b = fun z =>
    ((Real.sqrt (a.factorial : ℝ) : ℂ) * (Real.sqrt (b.factorial : ℝ) : ℂ))⁻¹ *
      (conj (z ^ a) * z ^ b * (density z : ℂ)) from funext (gauss_factor_rewrite a b)]
  apply Integrable.const_mul
  let G (z : ℂ) := Real.exp (-(‖z‖ ^ 2))
  have h0 : Integrable G := by
    simpa only [G, Nat.mul_zero, pow_zero, one_mul] using
      gkkt_radial_gaussian_integrable (volume : Measure ℂ) 0 0 (by simp)
  have hp : Integrable (fun z : ℂ => ‖z‖ ^ (2 * (a + b)) * G z) :=
    gkkt_radial_gaussian_integrable (volume : Measure ℂ) 0 (a + b) (by simp)
  have hG : Integrable (fun z : ℂ => Real.pi⁻¹ * (G z + ‖z‖ ^ (2 * (a + b)) * G z)) :=
    (h0.add hp).const_mul _
  apply hG.mono'
  · have hd : Continuous density := by unfold density; fun_prop
    exact ((continuous_star.comp (continuous_id.pow a)).mul (continuous_id.pow b) |>.mul
      (Complex.continuous_ofReal.comp hd)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (nonneg z), ← pow_add]
    have hpow : ‖z‖ ^ (a + b) ≤ 1 + ‖z‖ ^ (2 * (a + b)) := by
      by_cases h : ‖z‖ ≤ 1
      · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) (by omega)).trans
          (le_add_of_nonneg_left (by norm_num))
    rw [density, Complex.normSq_eq_norm_sq]
    change ‖z‖ ^ (a + b) * (Real.pi⁻¹ * G z) ≤
      Real.pi⁻¹ * (G z + ‖z‖ ^ (2 * (a + b)) * G z)
    calc
      _ ≤ (1 + ‖z‖ ^ (2 * (a + b))) * (Real.pi⁻¹ * G z) :=
        mul_le_mul_of_nonneg_right hpow (by unfold G; positivity)
      _ = _ := by ring

/-- Product density of the independent standard coordinates. -/
noncomputable def occGaussian (m : ℕ) (z : Fin m → ℂ) : ℝ := ∏ i, density (z i)

private theorem occ_gauss_factor {m n : ℕ} (s t : Occupation m n) (z : Fin m → ℂ) :
    conj (occMonomial s z) * occMonomial t z * (occGaussian m z : ℂ) =
      ∏ i, gaussFactor (s.val i : ℕ) (t.val i : ℕ) (z i) := by
  simp only [occMonomial, occGaussian, gaussFactor, map_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]

/-- The occupation monomials are orthonormal under the independent complex
Gaussian coordinates. The formula holds for every degree and dimension. -/
theorem occ_gauss_gram {m n : ℕ} (s t : Occupation m n) :
    (∫ z : Fin m → ℂ, conj (occMonomial s z) * occMonomial t z * (occGaussian m z : ℂ)) =
      if s = t then 1 else 0 := by
  simp_rw [occ_gauss_factor]
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [gauss_factor_moment]
  split
  · next h => subst t; simp
  · next h =>
    have hne : ∃ i, (s.val i : ℕ) ≠ (t.val i : ℕ) := by
      by_contra! hall
      exact h (Subtype.ext (funext fun i => Fin.ext (hall i)))
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem occ_gauss_int {m n : ℕ} (s t : Occupation m n) :
    Integrable (fun z : Fin m → ℂ =>
      conj (occMonomial s z) * occMonomial t z * (occGaussian m z : ℂ)) := by
  simp_rw [occ_gauss_factor]
  exact Integrable.fintype_prod fun i => gauss_factor_int (s.val i : ℕ) (t.val i : ℕ)

/-- Integrating the squared polynomial modulus gives exactly the squared
norm of its occupation coefficients. -/
theorem occ_gauss_norm {m n : ℕ} (v : Occupation m n → ℂ) :
    (∫ z : Fin m → ℂ, ‖occEvaluate z v‖ ^ 2 * occGaussian m z) = ∑ s, ‖v s‖ ^ 2 := by
  let g (s t : Occupation m n) (z : Fin m → ℂ) :=
    (conj (v s) * v t) * (conj (occMonomial s z) * occMonomial t z * (occGaussian m z : ℂ))
  have hg (s t : Occupation m n) : Integrable (g s t) :=
    (occ_gauss_int s t).const_mul _
  have he (z : Fin m → ℂ) :
      ((‖occEvaluate z v‖ ^ 2 * occGaussian m z : ℝ) : ℂ) = ∑ s, ∑ t, g s t z := by
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    change (conj (∑ s, v s * occMonomial s z) * (∑ t, v t * occMonomial t z)) *
      (occGaussian m z : ℂ) = _
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by dsimp only [g]; ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun t _ => hg s t))]
  simp_rw [integral_finsetSum _ (fun t _ => hg _ t), g, integral_const_mul, occ_gauss_gram]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_eq_single s]
  · rw [ite_eq_left rfl, mul_one, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  · intro t ht
    rw [ite_eq_right (Ne.symm ht), mul_zero]

end Qatlib.Papers.PurifyLearn24.MainResults
