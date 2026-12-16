/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTQuartic
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTCentered

@[expose] public section

/-!
# Mean of the actual Haar least-squares test statistic

The uniformly random Haar basis measurement reproduces the mean of the
uniform POVM estimator of [Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1),
Section VI.A and Eq. (14), for a pure input. The mixed overlap moment
follows by polarizing the already-proved scalar fourth moment.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators InnerProductSpace
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (inner_euclidean_fromVec)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The unweighted Haar row's mixed squared overlap with two normalized directions has the
pure-state two-design value, computed directly from its fourth moment. -/
theorem gkkt_haar_overlap_mixed_second (k : I) (ψ z : QState I)
    (hψ : Normalized ψ) (hz : Normalized z) :
    (∫ v, gkktOverlap ψ v * gkktOverlap z v ∂gkktHaarVectorLaw k) =
      (1 + gkktOverlap ψ z) /
        ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) + 1)) := by
  let ν := gkktHaarVectorLaw k
  let coef := (2 : ℝ) * (Fintype.card I - 1).factorial / (Fintype.card I - 1 + 2).factorial
  let x : EuclideanSpace ℂ I := WithLp.toLp 2 z
  let y : EuclideanSpace ℂ I := WithLp.toLp 2 ψ
  have hx : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hz
  have hy : ‖y‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; exact hψ
  let f (e : EuclideanSpace ℂ I) (v : QState I) := ‖inner ℂ (WithLp.toLp 2 v) e‖ ^ 4
  let a := gkktOverlap ψ
  let b := gkktOverlap z
  have hf (e : EuclideanSpace ℂ I) :
      Integrable (f e) ν ∧ (∫ v, f e v ∂ν) = coef * ‖e‖ ^ 4 :=
    gkkt_haar_euclidean_quartic k e
  have hx4 : ‖x‖ ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hx, one_pow]
  have hy4 : ‖y‖ ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hy, one_pow]
  have hpolar (v : QState I) :
      f (x + y) v + f (x - y) v + f (x + Complex.I • y) v + f (x - Complex.I • y) v =
        4 * f x v + 4 * f y v + 16 * (a v * b v) := by
    dsimp only [f]
    simp only [inner_add_right, inner_sub_right, inner_smul_right]
    rw [gkkt_scalar_quartic_polarize]
    have ha' : ‖inner ℂ (WithLp.toLp 2 v) y‖ ^ 2 = a v :=
      congrArg (fun c : ℂ => ‖c‖ ^ 2) (inner_euclidean_fromVec v ψ)
    have hb' : ‖inner ℂ (WithLp.toLp 2 v) x‖ ^ 2 = b v :=
      congrArg (fun c : ℂ => ‖c‖ ^ 2) (inner_euclidean_fromVec v z)
    rw [ha', hb']
    ring
  have hiab : Integrable (fun v => a v * b v) ν := by
    have hqa := gkkt_haar_overlap_pow_integrable k ψ hψ 2
    have hqb := gkkt_haar_overlap_pow_integrable k z hz 2
    apply (hqa.add hqb).mono' ((gkkt_overlap_continuous ψ).mul
      (gkkt_overlap_continuous z)).aestronglyMeasurable
    refine Filter.Eventually.of_forall (fun v => ?_)
    have hp : 0 ≤ a v * b v := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    change ‖a v * b v‖ ≤ a v ^ 2 + b v ^ 2
    rw [Real.norm_of_nonneg hp]
    nlinarith [sq_nonneg (a v - b v), sq_nonneg (a v + b v)]
  have hadd (g h : QState I → ℝ) (hg : Integrable g ν) (hh : Integrable h ν) :
      (∫ v, g v + h v ∂ν) = (∫ v, g v ∂ν) + ∫ v, h v ∂ν :=
    integral_add hg hh
  have hL :
      (∫ v, f (x + y) v + f (x - y) v + f (x + Complex.I • y) v + f (x - Complex.I • y) v ∂ν) =
        coef * (‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 + ‖x + Complex.I • y‖ ^ 4 + ‖x - Complex.I • y‖ ^ 4) := by
    rw [hadd (fun v => f (x + y) v + f (x - y) v + f (x + Complex.I • y) v)
      (f (x - Complex.I • y)) (((hf (x + y)).1.add (hf (x - y)).1).add (hf (x + Complex.I • y)).1)
      (hf (x - Complex.I • y)).1,
      hadd (fun v => f (x + y) v + f (x - y) v) (f (x + Complex.I • y))
        ((hf (x + y)).1.add (hf (x - y)).1) (hf (x + Complex.I • y)).1,
      hadd (f (x + y)) (f (x - y)) (hf (x + y)).1 (hf (x - y)).1,
      (hf (x + y)).2, (hf (x - y)).2, (hf (x + Complex.I • y)).2, (hf (x - Complex.I • y)).2]
    ring
  let M := ∫ v, a v * b v ∂ν
  have hR : (∫ v, 4 * f x v + 4 * f y v + 16 * (a v * b v) ∂ν) =
      8 * coef + 16 * M := by
    rw [hadd (fun v => 4 * f x v + 4 * f y v) (fun v => 16 * (a v * b v))
        (((hf x).1.const_mul 4).add ((hf y).1.const_mul 4)) (hiab.const_mul 16),
      hadd (fun v => 4 * f x v) (fun v => 4 * f y v)
        ((hf x).1.const_mul 4) ((hf y).1.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul, (hf x).2, (hf y).2, hx4, hy4]
    dsimp only [M]
    ring
  have hkey := hL.symm.trans ((integral_congr_ae (Filter.Eventually.of_forall hpolar)).trans hR)
  rw [gkkt_euclidean_quartic_polarize, hx, hy] at hkey
  have hxy : ‖inner ℂ x y‖ ^ 2 = gkktOverlap ψ z :=
    congrArg (fun c : ℂ => ‖c‖ ^ 2) (inner_euclidean_fromVec z ψ)
  rw [hxy] at hkey
  have hM : M = coef * (1 + gkktOverlap ψ z) / 2 := by
    linear_combination -hkey / 16
  let : Nonempty I := ⟨k⟩
  let d := Fintype.card I - 1
  have hd : d + 1 = Fintype.card I := Nat.sub_add_cancel Fintype.card_pos
  have hcoef : coef = 2 / ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) + 1)) := by
    change (2 : ℝ) * d.factorial / (d + 2).factorial =
      2 / ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) + 1))
    rw [show d + 2 = (d + 1) + 1 by omega, Nat.factorial_succ (d + 1), Nat.factorial_succ d, ← hd]
    push_cast
    field_simp [show (d.factorial : ℝ) ≠ 0 by positivity]
  change M = _
  rw [hM, hcoef]
  ring

/-- For a pure input, the expected fixed-direction least-squares test agrees exactly with
the target projector quadratic form after the deterministic identity is subtracted. -/
theorem gkkt_haar_test_qform_mean (k : I) (ψ z : QState I)
    (hψ : Normalized ψ) (hz : Normalized z) :
    (∫ v, gkktTestQform z v ∂gkktHaarMeasurementLaw ψ) = 1 + gkktOverlap ψ z := by
  rw [gkkt_haar_measurement_integral ψ k]
  have heq (v : QState I) :
      gkktOverlap ψ v * gkktTestQform z v =
      ((Fintype.card I : ℝ) + 1) * (gkktOverlap ψ v * gkktOverlap z v) := by
    unfold gkktTestQform
    ring
  simp_rw [heq, integral_const_mul]
  rw [gkkt_haar_overlap_mixed_second k ψ z hψ hz]
  let : Nonempty I := ⟨k⟩
  have hd : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  field_simp [hd.ne']

end Qatlib.Papers.AmpInvReqTang26.Reductions
