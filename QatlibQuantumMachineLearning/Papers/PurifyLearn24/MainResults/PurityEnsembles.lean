/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTBornMoments
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Purity separation for the two rank-two ensembles

[PurifyLearn24], Appendix C.2 compares the mixtures with weights
`(9/10, 1/10)` and `(1/2, 1/2)`. The actual Haar row law has mean
squared overlap `1/d` with each fixed unit vector, giving a purity
separation that a sufficiently accurate purity estimator can test.
-/

set_option autoImplicit false

open Matrix MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AmpInvReqTang26.Reductions
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A mixture of two rank-one pure-state operators. -/
noncomputable def purityMixture (w : ℝ) (u v : QState I) : Matrix I I ℂ :=
  (w : ℂ) • outerProduct u + ((1 - w : ℝ) : ℂ) • outerProduct v

omit [DecidableEq I] in
private theorem outer_overlap_trace (u v : QState I) :
    (outerProduct u * outerProduct v).trace = (gkktOverlap u v : ℂ) := by
  have h : (outerProduct u * outerProduct v).trace = Inner v u * Inner u v := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerProduct_apply, inner_apply]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, BornBridge.inner_conj_symm u v, Complex.mul_conj, Complex.normSq_eq_norm_sq, gkktOverlap]

/-- The purity of the rank-two mixture has an explicit overlap term. -/
theorem mixture_purity (w : ℝ) (u v : QState I) (hu : Normalized u) (hv : Normalized v) :
    ((purityMixture w u v ^ 2).trace).re =
      w ^ 2 + (1 - w) ^ 2 + 2 * w * (1 - w) * gkktOverlap u v := by
  have huu : (outerProduct u * outerProduct u).trace = 1 := by
    rw [outer_overlap_trace, gkktOverlap, inner_self_eq_one hu]
    norm_num
  have hvv : (outerProduct v * outerProduct v).trace = 1 := by
    rw [outer_overlap_trace, gkktOverlap, inner_self_eq_one hv]
    norm_num
  have hvu := (Matrix.trace_mul_comm (outerProduct v) (outerProduct u)).trans (outer_overlap_trace u v)
  simp only [purityMixture, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, huu, hvv, hvu, outer_overlap_trace u v, mul_one]
  push_cast
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_self,
    zero_mul, mul_zero, sub_zero]
  ring

/-- Conditional on either fixed unit component, the other Haar component
has the first squared-overlap moment `1/d`. -/
theorem purity_overlap_mean (u : QState I) (hu : Normalized u) (k : I) :
    (∫ v, gkktOverlap u v ∂gkktHaarVectorLaw k) = 1 / (Fintype.card I : ℝ) := by
  have h := gkkt_haar_overlap_moment k u hu 1
  have hd : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨k⟩
  have hsucc : Fintype.card I - 1 + 1 = Fintype.card I := by omega
  have hh : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hh' : ((Fintype.card I - 1).factorial : ℝ) ≠ 0 := by positivity
  have hfact : (Fintype.card I).factorial =
      Fintype.card I * (Fintype.card I - 1).factorial := by
    calc
      _ = (Fintype.card I - 1 + 1).factorial := congrArg Nat.factorial hsucc.symm
      _ = _ := by rw [Nat.factorial_succ, hsucc]
  calc
    _ = ((Fintype.card I - 1).factorial : ℝ) / (Fintype.card I).factorial := by
      simpa [gkktOverlap, hsucc] using h
    _ = _ := by
      rw [hfact, Nat.cast_mul]
      field_simp

/-- The exact mean purity when one component is fixed and normalized
and the other is an independent Haar component. -/
theorem mixture_mean (w : ℝ) (u : QState I) (hu : Normalized u) (k : I) :
    (∫ v, ((purityMixture w u v ^ 2).trace).re ∂gkktHaarVectorLaw k) =
      w ^ 2 + (1 - w) ^ 2 + 2 * w * (1 - w) / (Fintype.card I : ℝ) := by
  let μ := gkktHaarVectorLaw k
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_vector_univ k⟩
  have hn : ∀ᵐ v ∂μ, Normalized v := by
    have hc : Continuous (fun v : QState I => ∑ i, Complex.normSq (v i)) :=
      continuous_finsetSum _ (fun i _ => Complex.continuous_normSq.comp (continuous_apply i))
    suffices h : ∀ᵐ v : QState I ∂μ, (∑ i, Complex.normSq (v i)) = 1 by
      exact h.mono (fun v hv => by simpa [Normalized, BornProb, Complex.normSq_eq_norm_sq] using hv)
    have hm : MeasurableSet {v : QState I | (∑ i, Complex.normSq (v i)) = 1} :=
      measurableSet_eq_fun hc.measurable measurable_const
    unfold μ gkktHaarVectorLaw
    refine (ae_map_iff (gkkt_haar_basis_vector_measurable k).aemeasurable hm).2 ?_
    exact Filter.Eventually.of_forall (fun V => by
      simpa [Normalized, BornProb, Complex.normSq_eq_norm_sq] using
        gkkt_haar_basis_vector_normalized V k)
  have hi : Integrable (gkktOverlap u) μ := by
    simpa only [pow_one] using gkkt_haar_overlap_pow_integrable k u hu 1
  calc
    _ = ∫ v, (w ^ 2 + (1 - w) ^ 2) + (2 * w * (1 - w)) * gkktOverlap u v ∂μ :=
      integral_congr_ae (hn.mono (fun v hv => mixture_purity w u v hu hv))
    _ = _ := by
      rw [integral_add (integrable_const _) (hi.const_mul _), integral_const,
        integral_const_mul, purity_overlap_mean u hu k]
      simp only [probReal_univ, one_smul]
      ring

/-- For the 9:1 ensemble in [PurifyLearn24], Appendix C.2, the exact
coefficient of the reciprocal dimension in Eq. (C8) is 9/50. -/
theorem purity_mean_9_1 (u : QState I) (hu : Normalized u) (k : I) :
    (∫ v, ((purityMixture (9 / 10) u v ^ 2).trace).re ∂gkktHaarVectorLaw k) =
      41 / 50 + (9 / 50) / (Fintype.card I : ℝ) := by
  rw [mixture_mean (9 / 10) u hu k]
  norm_num

/-- Markov's inequality on the actual Haar law controls the large-overlap
event used by the equal-weight mixture test. -/
theorem purity_overlap_tail (u : QState I) (hu : Normalized u) (k : I) {a : ℝ}
    (ha : 0 < a) :
    (gkktHaarVectorLaw k).real {v | a ≤ gkktOverlap u v} ≤
      1 / (a * (Fintype.card I : ℝ)) := by
  have hi : Integrable (gkktOverlap u) (gkktHaarVectorLaw k) := by
    simpa only [pow_one] using gkkt_haar_overlap_pow_integrable k u hu 1
  have hn : 0 ≤ᵐ[gkktHaarVectorLaw k] gkktOverlap u :=
    Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  have hm := mul_meas_ge_le_integral_of_nonneg hn hi a
  rw [purity_overlap_mean u hu k] at hm
  have hd : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨k⟩)
  apply (le_div_iff₀ (mul_pos ha hd)).mpr
  calc
    _ = (a * (gkktHaarVectorLaw k).real {v | a ≤ gkktOverlap u v}) *
        (Fintype.card I : ℝ) := by ring
    _ ≤ (1 / (Fintype.card I : ℝ)) * (Fintype.card I : ℝ) :=
      mul_le_mul_of_nonneg_right hm hd.le
    _ = _ := div_mul_cancel₀ _ hd.ne'

/-- A threshold at `81/100` separates the two mixtures whenever the
equal-weight input has overlap at most `3/5` and the respective estimates
are accurate to `1/200`. -/
theorem purity_ensemble_test (u v : QState I) (hu : Normalized u) (hv : Normalized v)
    (x y : ℝ) (hx : |x - ((purityMixture (9 / 10) u v ^ 2).trace).re| ≤ 1 / 200)
    (hy : |y - ((purityMixture (1 / 2) u v ^ 2).trace).re| ≤ 1 / 200)
    (hoverlap : gkktOverlap u v ≤ 3 / 5) : y < 81 / 100 ∧ 81 / 100 < x := by
  rw [mixture_purity _ _ _ hu hv] at hx hy
  have hn : 0 ≤ gkktOverlap u v := sq_nonneg _
  constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]

end Qatlib.Papers.PurifyLearn24.MainResults
