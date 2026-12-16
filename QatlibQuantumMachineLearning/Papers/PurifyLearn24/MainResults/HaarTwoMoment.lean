/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CrossMoment
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two factors of an actual Haar product moment

For the mixed-label comparison of [PurifyLearn24], Appendix C.2.b, the
one-vector Haar product moment for two factors has a direct expression
from the Haar fourth moment. The normalization handles arbitrary slices
of bipartite effect vectors, including zero slices.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.Reductions
open MeasureTheory
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

private theorem linear_overlap {I : Type} [Fintype I] (f x : I → ℂ) :
    linearWeight f x = gkktOverlap (star f) x := by
  unfold linearWeight gkktOverlap
  rw [inner_apply]
  have he : (∑ i, (starRingEnd ℂ) (x i) * (star f) i) = star (∑ i, f i * x i) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_mul, Pi.star_apply, starRingEnd_apply]
  rw [he, norm_star]

private theorem linear_norm_weight {I : Type} [Fintype I] (f : I → ℂ)
    (h : 0 < (∑ i, ‖f i‖ ^ 2)) :
    ∃ u : QState I, Normalized u ∧ ∀ x, linearWeight f x = (∑ i, ‖f i‖ ^ 2) * gkktOverlap u x := by
  let a : ℝ := ∑ i, ‖f i‖ ^ 2
  let c := Real.sqrt a
  have hc : 0 < c := Real.sqrt_pos.mpr h
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let u : QState I := fun i => (c : ℂ)⁻¹ * star (f i)
  have hscale (i : I) : (c : ℂ) * u i = (star f) i := by
    simp [u, hcC]
  have hsq : c ^ 2 = a := Real.sq_sqrt h.le
  refine ⟨u, ?_, ?_⟩
  · change (∑ i, ‖u i‖ ^ 2) = 1
    simp only [u, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, norm_star, mul_pow]
    rw [← Finset.mul_sum]
    change c⁻¹ ^ 2 * a = 1
    rw [inv_pow, hsq, inv_mul_cancel₀ h.ne']
  · intro x
    rw [linear_overlap]
    simp only [gkktOverlap, inner_apply, ← hscale]
    have he : (∑ i, (starRingEnd ℂ) (x i) * ((c : ℂ) * u i)) =
        (c : ℂ) * ∑ i, (starRingEnd ℂ) (x i) * u i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [he, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, hsq]

/-- The true Haar law gives the two-factor product-moment lower bound.
Its denominator is the product of the dimension and its successor. -/
theorem haar_two_floor {I : Type} [Fintype I] [DecidableEq I] (k : I) :
    ProductMomentFloor (Fin 2) (gkktHaarVectorLaw k)
      (1 / ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) + 1))) := by
  intro f
  simp only [Fin.prod_univ_two]
  let A : ℝ := ∑ i, ‖f 0 i‖ ^ 2
  let B : ℝ := ∑ i, ‖f 1 i‖ ^ 2
  let D : ℝ := (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) + 1)
  change 1 / D * (A * B) ≤ ∫ x, linearWeight (f 0) x * linearWeight (f 1) x ∂gkktHaarVectorLaw k
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hn : 0 ≤ ∫ x, linearWeight (f 0) x * linearWeight (f 1) x ∂gkktHaarVectorLaw k :=
    integral_nonneg fun _ => by unfold linearWeight; positivity
  rcases hA.eq_or_lt with ha | ha
  · simpa only [← ha, zero_mul, mul_zero] using hn
  rcases hB.eq_or_lt with hb | hb
  · simpa only [← hb, mul_zero] using hn
  obtain ⟨u, hu, hx⟩ := linear_norm_weight (f 0) ha
  obtain ⟨v, hv, hy⟩ := linear_norm_weight (f 1) hb
  have hfun (x : I → ℂ) : linearWeight (f 0) x * linearWeight (f 1) x =
      (A * B) * (gkktOverlap u x * gkktOverlap v x) := by
    rw [hx, hy]
    change (A * gkktOverlap u x) * (B * gkktOverlap v x) = _
    ring
  simp_rw [hfun]
  rw [integral_const_mul, gkkt_haar_overlap_mixed_second k u v hu hv]
  change 1 / D * (A * B) ≤ A * B * ((1 + gkktOverlap u v) / D)
  rw [mul_comm (1 / D)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hB)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by dsimp only [D]; positivity)

end Qatlib.Papers.PurifyLearn24.MainResults
