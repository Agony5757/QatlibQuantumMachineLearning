/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Probability.Distributions.ProbabilityCore.Concentration.ComplexMixed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orthogonality for monomials of a complex Gaussian

The occupation coefficients used in [PurifyLearn24], Eq. (C20), can be
compared through their polynomial moments. At one complex coordinate,
rotating the Gaussian gives vanishing mixed moments for different powers.
The equal-power moment is the factorial radial moment.
-/

set_option autoImplicit false

open MeasureTheory ComplexConjugate
open Qatlib.Foundations.ProbabilityCore.Concentration
open ComplexShift

namespace Qatlib.Papers.PurifyLearn24.MainResults

private theorem gaussian_monomial_lt {a b : ℕ} (hab : a < b) :
    (∫ z : ℂ, conj (z ^ a) * z ^ b * (density z : ℂ)) = 0 := by
  let d := b - a
  have hd : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hab).ne'
  let c := Complex.exp (((Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hc₀ : c ≠ 0 := Complex.exp_ne_zero _
  have hpow : c ^ d = -1 := by
    rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, mul_div_cancel₀ _ hd, Complex.exp_pi_mul_I]
  have hca : conj (c ^ a) * c ^ a = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_pow, hc,
      one_pow, one_pow, Complex.ofReal_one]
  have hphase : conj (c ^ a) * c ^ b = -1 := by
    calc
      _ = conj (c ^ a) * (c ^ a * c ^ d) := by rw [← pow_add, Nat.add_sub_of_le hab.le]
      _ = _ := by rw [← mul_assoc, hca, hpow, one_mul]
  let A : ℂ ≃ₗᵢ[ℝ] ℂ :=
    ⟨(LinearEquiv.smulOfNeZero ℂ ℂ c hc₀).restrictScalars ℝ, fun z => by
      change ‖c * z‖ = ‖z‖
      rw [norm_mul, hc, one_mul]⟩
  let f (z : ℂ) := conj (z ^ a) * z ^ b * (density z : ℂ)
  have hcomp (z : ℂ) : f (A z) = -f z := by
    change conj ((c * z) ^ a) * (c * z) ^ b * (density (c * z) : ℂ) = -f z
    have hden : density (c * z) = density z := by
      simp only [density, Complex.normSq_eq_norm_sq, norm_mul, hc, one_mul]
    rw [hden, mul_pow, mul_pow, map_mul]
    calc
      _ = (conj (c ^ a) * c ^ b) * f z := by dsimp only [f]; ring
      _ = _ := by rw [hphase, neg_one_mul]
  have h := A.measurePreserving.integral_comp A.toMeasurableEquiv.measurableEmbedding f
  change (∫ z : ℂ, f (A z)) = ∫ z : ℂ, f z at h
  simp_rw [hcomp, integral_neg] at h
  change (∫ z : ℂ, f z) = 0
  linear_combination -(1 / 2 : ℂ) * h

/-- The genuine complex standard Gaussian diagonalizes mixed powers.
Equal powers integrate to the factorial, and distinct powers integrate to zero. -/
theorem gaussian_monomial (a b : ℕ) :
    (∫ z : ℂ, conj (z ^ a) * z ^ b * (density z : ℂ)) =
      if a = b then (a.factorial : ℂ) else 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [ite_eq_right hab.ne]
    exact gaussian_monomial_lt hab
  · rw [ite_eq_left rfl]
    exact ComplexMixed.balanced _
  · rw [ite_eq_right hba.ne']
    have h : (fun z : ℂ => conj (z ^ a) * z ^ b * (density z : ℂ)) =
        fun z => conj (conj (z ^ b) * z ^ a * (density z : ℂ)) := by
      funext z
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj, mul_comm _ (conj (z ^ a))]
    rw [h, integral_conj, gaussian_monomial_lt hba, map_zero]

end Qatlib.Papers.PurifyLearn24.MainResults
