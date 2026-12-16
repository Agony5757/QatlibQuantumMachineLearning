/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PurityEnsembles
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.EnsembleTranscript
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# From a purity estimator to a test on the actual Haar ensembles

For the two ensembles in [PurifyLearn24], Appendix C.2, thresholding a
purity estimator at `81/100` gives a finite equal-prior test. The 9:1
ensemble is always above the threshold when the estimate is accurate.
For the equal-weight ensemble, a genuine Haar overlap tail bound pays
for observations for which the same threshold may fail.
-/

set_option autoImplicit false

open Matrix MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.Reductions
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

/-- Average the finite transcript law over the two independent hidden
Haar vectors. The two vectors are drawn once for the whole transcript. -/
noncomputable def haarPurityLaw (k : I) (P : QState I × QState I → FinDist X)
    (hP : ∀ x, Measurable (fun uv => (P uv).prob x)) : FinDist X := by
  let ν := gkktHaarVectorLaw k
  letI : IsProbabilityMeasure ν := ⟨gkkt_haar_vector_univ k⟩
  exact meanFiniteLaw (ν.prod ν) P hP

/-- The high-purity decision associated with a reported estimate at each leaf. -/
noncomputable def purityDecision (est : X → ℝ) (x : X) : ℝ :=
  if 81 / 100 < est x then 1 else 0

/-- The actual Haar vector law is supported on normalized vectors. -/
theorem haar_unit_ae (k : I) : ∀ᵐ u ∂gkktHaarVectorLaw k, Normalized u := by
  have hm : MeasurableSet {u : QState I | Normalized u} := by
    have hc : Continuous (fun u : QState I => ∑ i, ‖u i‖ ^ 2) :=
      continuous_finsetSum _ (fun i _ => (continuous_apply i).norm.pow 2)
    exact hc.measurable (measurableSet_singleton (1 : ℝ))
  unfold gkktHaarVectorLaw
  exact (ae_map_iff (gkkt_haar_basis_vector_measurable k).aemeasurable hm).mpr
    (Filter.Eventually.of_forall fun V => gkkt_haar_basis_vector_normalized V k)

private theorem haar_expect (k : I) (P : QState I × QState I → FinDist X)
    (hP : ∀ x, Measurable (fun uv => (P uv).prob x)) (f : X → ℝ) :
    let ν := gkktHaarVectorLaw k
    (haarPurityLaw k P hP).expect f = ∫ uv, (P uv).expect f ∂(ν.prod ν) := by
  let ν := gkktHaarVectorLaw k
  let : IsProbabilityMeasure ν := ⟨gkkt_haar_vector_univ k⟩
  change (∑ x, (∫ uv, (P uv).prob x ∂(ν.prod ν)) * f x) =
    ∫ uv, ∑ x, (P uv).prob x * f x ∂(ν.prod ν)
  rw [integral_finsetSum _ (fun x _ => (ensemble_prob_integrable (ν.prod ν) P hP x).mul_const (f x))]
  simp only [integral_mul_const]

private theorem haar_expect_int (k : I) (P : QState I × QState I → FinDist X)
    (hP : ∀ x, Measurable (fun uv => (P uv).prob x)) (f : X → ℝ) :
    Integrable (fun uv => (P uv).expect f) ((gkktHaarVectorLaw k).prod (gkktHaarVectorLaw k)) := by
  let ν := gkktHaarVectorLaw k
  let : IsProbabilityMeasure ν := ⟨gkkt_haar_vector_univ k⟩
  exact integrable_finsetSum _ fun x _ => (ensemble_prob_integrable (ν.prod ν) P hP x).mul_const (f x)

private theorem purity_good_high (est : X → ℝ) (p : FinDist X) {s : ℝ} (hs : 41 / 50 ≤ s)
    (h : 5 / 6 ≤ ∑ z ∈ Finset.univ.filter (fun z => |est z - s| ≤ 1 / 200), p.prob z) :
    5 / 6 ≤ p.expect (purityDecision est) := by
  apply h.trans
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : |est z - s| ≤ 1 / 200
  · have hdec : 81 / 100 < est z := by linarith [(abs_le.mp hz).1]
    simp only [ite_eq_left hz, purityDecision, ite_eq_left hdec, mul_one]
    exact le_rfl
  · rw [ite_eq_right hz]
    exact mul_nonneg (p.nonneg z) (by unfold purityDecision; positivity)

private theorem purity_good_low (est : X → ℝ) (p : FinDist X) {s : ℝ} (hs : s ≤ 4 / 5)
    (h : 5 / 6 ≤ ∑ z ∈ Finset.univ.filter (fun z => |est z - s| ≤ 1 / 200), p.prob z) :
    p.expect (purityDecision est) ≤ 1 / 6 := by
  have hh : p.expect (purityDecision est) +
      (∑ z ∈ Finset.univ.filter (fun z => |est z - s| ≤ 1 / 200), p.prob z) ≤ 1 := by
    rw [FinDist.expect, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply le_trans _ p.sum_one.le
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : |est z - s| ≤ 1 / 200
    · have hdec : ¬ 81 / 100 < est z := by linarith [(abs_le.mp hz).2]
      simp only [ite_eq_left hz, purityDecision, ite_eq_right hdec, mul_zero, zero_add, le_refl]
    · rw [ite_eq_right hz, add_zero]
      apply mul_le_of_le_one_right (p.nonneg z)
      unfold purityDecision
      split <;> norm_num
  linarith

private theorem purity_decision_le_one (est : X → ℝ) (p : FinDist X) :
    p.expect (purityDecision est) ≤ 1 := by
  rw [FinDist.expect, ← p.sum_one]
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_of_le_one_right (p.nonneg z)
  unfold purityDecision
  split <;> norm_num

/-- In dimension at least four, accurate purity estimates with probability
at least five sixths on each rank-two ensemble member give an equal-prior
Haar-mixture test which succeeds with probability at least five eighths. -/
theorem purity_test_win (k : I) (hD : 4 ≤ Fintype.card I) (est : X → ℝ)
    (P₁ P₂ : QState I × QState I → FinDist X)
    (hm₁ : ∀ x, Measurable (fun uv => (P₁ uv).prob x))
    (hm₂ : ∀ x, Measurable (fun uv => (P₂ uv).prob x))
    (h₁ : ∀ u v, Normalized u → Normalized v →
      5 / 6 ≤ ∑ x ∈ Finset.univ.filter
        (fun x => |est x - ((purityMixture (9 / 10) u v ^ 2).trace).re| ≤ 1 / 200), (P₁ (u,v)).prob x)
    (h₂ : ∀ u v, Normalized u → Normalized v →
      5 / 6 ≤ ∑ x ∈ Finset.univ.filter
        (fun x => |est x - ((purityMixture (1 / 2) u v ^ 2).trace).re| ≤ 1 / 200), (P₂ (u,v)).prob x) :
    5 / 8 ≤ leafTestWin (haarPurityLaw k P₁ hm₁) (haarPurityLaw k P₂ hm₂) (purityDecision est) := by
  let ν := gkktHaarVectorLaw k
  let : IsProbabilityMeasure ν := ⟨gkkt_haar_vector_univ k⟩
  let f := purityDecision est
  let F₁ (uv : QState I × QState I) := (P₁ uv).expect f
  let F₂ (uv : QState I × QState I) := (P₂ uv).expect f
  have hi₁ : Integrable F₁ (ν.prod ν) := haar_expect_int k P₁ hm₁ f
  have hi₂ : Integrable F₂ (ν.prod ν) := haar_expect_int k P₂ hm₂ f
  have hunit : ∀ᵐ u ∂ν, Normalized u := haar_unit_ae k
  have hgood : 5 / 6 ≤ ∫ uv, F₁ uv ∂(ν.prod ν) := by
    rw [integral_prod _ hi₁]
    calc
      _ = ∫ _ : QState I, (5 / 6 : ℝ) ∂ν := by simp
      _ ≤ _ := by
        apply integral_mono_ae (integrable_const _) hi₁.integral_prod_left
        filter_upwards [hunit, hi₁.prod_right_ae] with u hu hrow
        calc
          _ = ∫ _ : QState I, (5 / 6 : ℝ) ∂ν := by simp
          _ ≤ _ := by
            apply integral_mono_ae (integrable_const _) hrow
            filter_upwards [hunit] with v hv
            apply purity_good_high est (P₁ (u,v)) _ (h₁ u v hu hv)
            rw [mixture_purity _ _ _ hu hv]
            have hp : 0 ≤ gkktOverlap u v := sq_nonneg _
            linarith
  have hbad : (∫ uv, F₂ uv ∂(ν.prod ν)) ≤ 1 / 6 + 5 / 12 := by
    rw [integral_prod _ hi₂]
    have hdim : (4 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hD
    calc
      _ ≤ ∫ _ : QState I, (1 / 6 + 5 / 12 : ℝ) ∂ν := by
        apply integral_mono_ae hi₂.integral_prod_left (integrable_const _)
        filter_upwards [hunit, hi₂.prod_right_ae] with u hu hrow
        let A : Set (QState I) := {v | (3 / 5 : ℝ) ≤ gkktOverlap u v}
        have hA : MeasurableSet A := measurableSet_le measurable_const (gkkt_overlap_continuous u).measurable
        let g : QState I → ℝ := A.indicator (fun _ => 1)
        have hg : Integrable g ν := (integrable_const (1 : ℝ)).indicator hA
        have hr : ν.real A ≤ 5 / 12 := (purity_overlap_tail u hu k (by norm_num)).trans (by
          apply (div_le_iff₀ (show 0 < (3 / 5 : ℝ) * (Fintype.card I : ℝ) by positivity)).mpr
          linarith)
        calc
          _ ≤ ∫ v, (1 / 6 : ℝ) + g v ∂ν := by
            apply integral_mono_ae hrow ((integrable_const _).add hg)
            filter_upwards [hunit] with v hv
            change F₂ (u, v) ≤ (1 / 6 : ℝ) + g v
            by_cases hh : v ∈ A
            · rw [show g v = 1 from Set.indicator_of_mem hh _]
              exact (purity_decision_le_one est (P₂ (u,v))).trans (by norm_num)
            · rw [show g v = 0 from Set.indicator_of_notMem hh _, add_zero]
              apply purity_good_low est (P₂ (u,v)) _ (h₂ u v hu hv)
              rw [mixture_purity _ _ _ hu hv]
              have ho : gkktOverlap u v < 3 / 5 := lt_of_not_ge hh
              linarith
          _ = 1 / 6 + ν.real A := by
            have hgi : (∫ v, g v ∂ν) = ν.real A := integral_indicator_one hA
            rw [integral_add (integrable_const _) hg, hgi]
            simp
          _ ≤ _ := add_le_add le_rfl hr
      _ = _ := by simp
  unfold leafTestWin
  rw [haar_expect k P₁ hm₁, haar_expect k P₂ hm₂]
  change 5 / 8 ≤ (1 + (∫ uv, F₁ uv ∂(ν.prod ν)) - (∫ uv, F₂ uv ∂(ν.prod ν))) / 2
  linarith

end Qatlib.Papers.PurifyLearn24.MainResults
