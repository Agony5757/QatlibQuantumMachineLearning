/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpInvReqTang26.Reductions.GKKTHaarMoments
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-!
# Higher moments of the actual Born-weighted Haar observations

Section VII.D in [Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1)
bounds powers of the observed overlap with an arbitrary fixed test
direction. The density of the physical measurement contributes one
factor of squared overlap with the input. A weighted arithmetic–
geometric mean compares the mixed moment with equal unweighted moments
of one higher order.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Trainability23.HaarAverages (haarUnitaryGroup haarUnitaryGroup_univ)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

local instance bornMomentMatrixMeasurable (m n : Type*) [Fintype m] [Fintype n] :
    MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The squared overlap used in the GKKT quadratic-form statistic. -/
def gkktOverlap (z v : QState I) : ℝ :=
  ‖Qatlib.Foundations.PureStateMath.Inner v z‖ ^ 2

/-- The real version of the Born weighting identity for the expectation of an arbitrary test. -/
theorem gkkt_haar_measurement_integral (ψ : QState I) (k : I) (f : QState I → ℝ) :
    (∫ v, f v ∂gkktHaarMeasurementLaw ψ) =
    (Fintype.card I : ℝ) * ∫ v, gkktOverlap ψ v * f v ∂gkktHaarVectorLaw k := by
  have hfin : ∀ᵐ v ∂gkktHaarVectorLaw k, gkktBornWeight ψ v < ∞ :=
    Filter.Eventually.of_forall (fun v => ENNReal.ofReal_lt_top)
  rw [gkkt_haar_measurement_weighted ψ k, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul (gkkt_born_weight_measurable ψ) hfin]
  simp only [gkktBornWeight, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_natCast,
    smul_eq_mul, gkktOverlap]

omit [DecidableEq I] in
/-- Squared overlaps against a fixed vector are continuous on the coordinate space. -/
theorem gkkt_overlap_continuous (z : QState I) : Continuous (gkktOverlap z) := by
  unfold gkktOverlap Qatlib.Foundations.PureStateMath.Inner dotProduct
  exact (continuous_finsetSum _ (fun i _ =>
    ((continuous_star.comp (continuous_apply i)).mul continuous_const))).norm.pow 2

/-- The true Haar row law has mass one. -/
theorem gkkt_haar_vector_univ (k : I) : gkktHaarVectorLaw k Set.univ = 1 := by
  rw [gkktHaarVectorLaw, Measure.map_apply (gkkt_haar_basis_vector_measurable k)
    MeasurableSet.univ, Set.preimage_univ, haarUnitaryGroup_univ]

/-- The powers of the unweighted overlap are integrable, since on the physical unit basis
vectors the overlap is a probability. -/
theorem gkkt_haar_overlap_pow_integrable (k : I) (z : QState I) (hz : Normalized z) (p : ℕ) :
    Integrable (fun v => gkktOverlap z v ^ p) (gkktHaarVectorLaw k) := by
  let : IsProbabilityMeasure (gkktHaarVectorLaw k) := ⟨gkkt_haar_vector_univ k⟩
  have hcontinuous : Continuous (fun v => gkktOverlap z v ^ p) :=
    (gkkt_overlap_continuous z).pow p
  refine Integrable.of_bound hcontinuous.aestronglyMeasurable 1 ?_
  rw [gkktHaarVectorLaw, ae_map_iff (gkkt_haar_basis_vector_measurable k).aemeasurable
    (measurableSet_le hcontinuous.norm.measurable measurable_const)]
  refine Filter.Eventually.of_forall (fun V => ?_)
  have hprob : gkktOverlap z (gkktHaarBasisVector V k) =
      BornProb (ApplyGate (V : Matrix I I ℂ) z) k := by
    simp [gkktOverlap, gkktHaarBasisVector, Qatlib.Foundations.PureStateMath.Inner,
      ApplyGate, Matrix.mulVec, BornProb, dotProduct]
  rw [hprob, Real.norm_of_nonneg (pow_nonneg (bornProb_nonneg _ _) _)]
  have hle : BornProb (ApplyGate (V : Matrix I I ℂ) z) k ≤ 1 := by
    have hn := normalized_applyGate V.property hz
    change (∑ j : I, BornProb (ApplyGate (V : Matrix I I ℂ) z) j) = 1 at hn
    rw [← hn]
    exact Finset.single_le_sum (fun j _ => bornProb_nonneg _ j) (Finset.mem_univ k)
  exact pow_le_one₀ (bornProb_nonneg _ _) hle

/-- The density contributes one higher power in the upper mixed moment. -/
private theorem gkkt_overlap_amgm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    b * a ^ p ≤ (1 / ((p : ℝ) + 1)) * b ^ (p + 1) +
      ((p : ℝ) / ((p : ℝ) + 1)) * a ^ (p + 1) := by
  have hp : 0 < (p : ℝ) + 1 := by positivity
  let w := 1 / ((p : ℝ) + 1)
  let u := (p : ℝ) / ((p : ℝ) + 1)
  have hw : w + u = 1 := by dsimp [w, u]; field_simp; ring
  have h := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := w) (w₂ := u) (by dsimp [w]; positivity) (by dsimp [u]; positivity)
    (pow_nonneg hb (p + 1)) (pow_nonneg ha (p + 1)) hw
  rw [← Real.rpow_natCast b (p + 1), ← Real.rpow_natCast a (p + 1),
    ← Real.rpow_mul hb, ← Real.rpow_mul ha] at h
  have hw' : ((p + 1 : ℕ) : ℝ) * w = 1 := by dsimp [w]; push_cast; field_simp
  have hu' : ((p + 1 : ℕ) : ℝ) * u = p := by dsimp [u]; push_cast; field_simp
  rw [hw', hu', Real.rpow_one, Real.rpow_natCast] at h
  simpa only [w, u, Real.rpow_natCast] using h

/-- The p-th squared-overlap moment under the actual Born-weighted Haar experiment is bounded
by the dimension times the (p+1)-st unweighted Haar moment. -/
theorem gkkt_haar_born_overlap_moment (k : I) (ψ z : QState I)
    (hψ : Normalized ψ) (hz : Normalized z) (p : ℕ) :
    (∫ v, gkktOverlap z v ^ p ∂gkktHaarMeasurementLaw ψ) ≤
      (Fintype.card I : ℝ) * ((p + 1).factorial * (Fintype.card I - 1).factorial /
        (Fintype.card I - 1 + (p + 1)).factorial) := by
  rw [gkkt_haar_measurement_integral ψ k]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let w := 1 / ((p : ℝ) + 1)
  let u := (p : ℝ) / ((p : ℝ) + 1)
  let ν := gkktHaarVectorLaw k
  let a := gkktOverlap z
  let b := gkktOverlap ψ
  have hia := gkkt_haar_overlap_pow_integrable k z hz (p + 1)
  have hib := gkkt_haar_overlap_pow_integrable k ψ hψ (p + 1)
  have hua : Integrable (fun v => u * a v ^ (p + 1)) ν := hia.const_mul u
  have hwb : Integrable (fun v => w * b v ^ (p + 1)) ν := hib.const_mul w
  calc
    _ ≤ ∫ v, w * b v ^ (p + 1) + u * a v ^ (p + 1) ∂ν :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun v => by dsimp [b, a, gkktOverlap]; positivity))
        (hwb.add hua) (Filter.Eventually.of_forall (fun v =>
          gkkt_overlap_amgm (a v) (b v) (sq_nonneg _) (sq_nonneg _) p))
    _ = _ := by
      rw [integral_add hwb hua, integral_const_mul, integral_const_mul]
      have hmoment (y : QState I) (hy : Normalized y) :
          (∫ v, gkktOverlap y v ^ (p + 1) ∂ν) =
            (↑(p + 1).factorial : ℝ) * ↑(Fintype.card I - 1).factorial /
              ↑(Fintype.card I - 1 + (p + 1)).factorial := by
        simp only [gkktOverlap, ← pow_mul]
        exact gkkt_haar_overlap_moment k y hy (p + 1)
      rw [hmoment ψ hψ, hmoment z hz, ← add_mul, show w + u = 1 by
        dsimp [w, u]; field_simp; ring, one_mul]

/-- The dimension-scaled Born observation has the uniform upper moment (p+1) factorial for
every p. This bound has no assumption on the raw sampling law beyond the displayed physical
measurement and normalization of its input and test state. -/
theorem gkkt_haar_born_scaled_moment (k : I) (ψ z : QState I)
    (hψ : Normalized ψ) (hz : Normalized z) (p : ℕ) :
    (∫ v, ((Fintype.card I : ℝ) * gkktOverlap z v) ^ p ∂gkktHaarMeasurementLaw ψ) ≤
      ((p + 1).factorial : ℝ) := by
  let : Nonempty I := ⟨k⟩
  let d := Fintype.card I - 1
  have hd : d + 1 = Fintype.card I := Nat.sub_add_cancel Fintype.card_pos
  simp_rw [mul_pow, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (gkkt_haar_born_overlap_moment k ψ z hψ hz p)
    (by positivity)).trans ?_
  have hfactor : ((d.factorial : ℝ) * (Fintype.card I : ℝ) ^ (p + 1)) ≤
      ↑(d + (p + 1)).factorial := by
    have hn : d.factorial * Fintype.card I ^ (p + 1) ≤ (d + (p + 1)).factorial := by
      rw [← hd]
      exact Nat.factorial_mul_pow_le_factorial
    exact_mod_cast hn
  have hdenom : 0 < (↑(d + (p + 1)).factorial : ℝ) := by positivity
  calc
    _ = ((p + 1).factorial : ℝ) *
        (((d.factorial : ℝ) * (Fintype.card I : ℝ) ^ (p + 1)) / ↑(d + (p + 1)).factorial) := by
      dsimp [d]
      rw [pow_succ]
      ring
    _ ≤ _ := by
      nth_rw 2 [← mul_one ((p + 1).factorial : ℝ)]
      exact mul_le_mul_of_nonneg_left ((div_le_one hdenom).mpr hfactor) (by positivity)

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
