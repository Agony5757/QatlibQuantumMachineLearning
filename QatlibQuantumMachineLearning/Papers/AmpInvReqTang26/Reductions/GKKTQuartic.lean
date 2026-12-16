/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTBornMoments
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

/-!
# Fourth-moment polarization of the Haar basis law

Polarizing the unweighted fourth moment yields the mixed moment
required by the unbiased estimator in Section VI.A and Equation (14) of
[Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped BigOperators InnerProductSpace
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (inner_euclidean_fromVec)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- Four phases isolate the product of the two squared scalar norms from fourth powers. -/
theorem gkkt_scalar_quartic_polarize (a b : ℂ) :
    ‖a + b‖ ^ 4 + ‖a - b‖ ^ 4 + ‖a + Complex.I * b‖ ^ 4 + ‖a - Complex.I * b‖ ^ 4 =
      4 * ‖a‖ ^ 4 + 4 * ‖b‖ ^ 4 + 16 * ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl]
  simp only [pow_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

variable {I : Type} [Fintype I]

/-- The same four phases in Euclidean space isolate the squared Hermitian inner product. -/
theorem gkkt_euclidean_quartic_polarize (x y : EuclideanSpace ℂ I) :
    ‖x + y‖ ^ 4 + ‖x - y‖ ^ 4 + ‖x + Complex.I • y‖ ^ 4 + ‖x - Complex.I • y‖ ^ 4 =
      4 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 + 8 * ‖inner ℂ x y‖ ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl]
  simp only [pow_mul, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_smul_right,
    norm_smul, Complex.norm_I, one_mul, RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

variable [DecidableEq I]

/-- The fourth Haar overlap moment extends homogeneously from unit states to every complex
Euclidean vector. The fourth-power test is integrable also for these unnormalized vectors. -/
theorem gkkt_haar_euclidean_quartic (k : I) (x : EuclideanSpace ℂ I) :
    Integrable (fun v : QState I => ‖inner ℂ (WithLp.toLp 2 v) x‖ ^ 4) (gkktHaarVectorLaw k) ∧
      (∫ v : QState I, ‖inner ℂ (WithLp.toLp 2 v) x‖ ^ 4 ∂gkktHaarVectorLaw k) =
        (2 : ℝ) * (Fintype.card I - 1).factorial / (Fintype.card I - 1 + 2).factorial * ‖x‖ ^ 4 := by
  by_cases hx : x = 0
  · subst x
    simp
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y : EuclideanSpace ℂ I := (‖x‖ : ℂ)⁻¹ • x
  have hy : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm,
      inv_mul_cancel₀ hnorm.ne']
  have hscale : (‖x‖ : ℂ) • y = x := by
    have h : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm.ne'
    simp [y, smul_smul, mul_inv_cancel₀ h]
  have hz : Normalized (WithLp.ofLp y) := by
    change (∑ i, ‖y i‖ ^ 2) = 1
    rw [← EuclideanSpace.norm_sq_eq, hy, one_pow]
  have hid (v : QState I) : ‖inner ℂ (WithLp.toLp 2 v) x‖ ^ 4 =
      ‖x‖ ^ 4 * ‖Qatlib.Foundations.PureStateMath.Inner v (WithLp.ofLp y)‖ ^ 4 := by
    have hI : inner ℂ (WithLp.toLp 2 v) y =
        Qatlib.Foundations.PureStateMath.Inner v (WithLp.ofLp y) :=
      inner_euclidean_fromVec v (WithLp.ofLp y)
    calc
      _ = ‖inner ℂ (WithLp.toLp 2 v) ((‖x‖ : ℂ) • y)‖ ^ 4 := by rw [hscale]
      _ = _ := by
        rw [inner_smul_right, hI, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm,
          mul_pow]
  have hn : Integrable (fun v : QState I =>
      ‖Qatlib.Foundations.PureStateMath.Inner v (WithLp.ofLp y)‖ ^ 4) (gkktHaarVectorLaw k) := by
    simpa only [gkktOverlap, ← pow_mul] using
      gkkt_haar_overlap_pow_integrable k (WithLp.ofLp y) hz 2
  have hm := gkkt_haar_overlap_moment k (WithLp.ofLp y) hz 2
  simp_rw [hid]
  refine ⟨hn.const_mul _, ?_⟩
  rw [integral_const_mul]
  norm_num at hm
  rw [hm, mul_comm]

end Qatlib.Papers.AmpInvReqTang26.Reductions
