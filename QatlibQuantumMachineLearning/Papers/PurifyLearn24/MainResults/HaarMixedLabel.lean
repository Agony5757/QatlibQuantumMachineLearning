/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.HaarOccupationProduct
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CrossMoment
import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTBornMoments
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Actual two-label Haar moments

For the mixed-label part of [PurifyLearn24], Appendix C.2.b, the
single-vector product floor gives a bound for two independent Haar vectors
shared among all corresponding inputs. The proof applies to entangled and
unnormalized effect vectors and includes integrability for the Haar laws.
-/

set_option autoImplicit false

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.Reductions
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

private theorem haar_coordinates_le_one {m : ℕ} (k : Fin m) :
    ∀ᵐ z ∂gkktHaarVectorLaw k, ∀ i, ‖z i‖ ≤ 1 := by
  have hmeas : MeasurableSet {z : QState (Fin m) | ∀ i, ‖z i‖ ≤ 1} := by
    rw [show {z : QState (Fin m) | ∀ i, ‖z i‖ ≤ 1} =
      ⋂ i, {z : QState (Fin m) | ‖z i‖ ≤ 1} by ext z; simp]
    apply MeasurableSet.iInter
    exact fun i => measurableSet_le (continuous_apply i).norm.measurable measurable_const
  unfold gkktHaarVectorLaw
  refine (ae_map_iff (gkkt_haar_basis_vector_measurable k).aemeasurable hmeas).mpr ?_
  exact Filter.Eventually.of_forall fun V i => by
    have hsum := gkkt_haar_basis_vector_normalized V k
    have h := Finset.single_le_sum
      (f := fun j => ‖gkktHaarBasisVector V k j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    change (∑ j, ‖gkktHaarBasisVector V k j‖ ^ 2) = 1 at hsum
    rw [hsum] at h
    nlinarith

private theorem linear_weight_continuous {I : Type} [Fintype I] (c : I → ℂ) :
    Continuous (linearWeight c) :=
  (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).norm.pow _

private theorem weighted_sum_unit {I : Type} [Fintype I] (c z : I → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖∑ i, c i * z i‖ ≤ ∑ i, ‖c i‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hz i)

/-- A finite product of linear responses is integrable on the actual Haar sphere. -/
theorem haar_linear_int {m : ℕ} {R : Type} [Fintype R] (k : Fin m) (c : R → Fin m → ℂ) :
    Integrable (fun z => ∏ j, linearWeight (c j) z) (gkktHaarVectorLaw k) := by
  let : IsProbabilityMeasure (gkktHaarVectorLaw k) := ⟨gkkt_haar_vector_univ k⟩
  have hc : Continuous (fun z => ∏ j, linearWeight (c j) z) :=
    continuous_finsetProd _ fun j _ => linear_weight_continuous (c j)
  apply Integrable.of_bound hc.aestronglyMeasurable (∏ j, (∑ i, ‖c j i‖) ^ 2)
  filter_upwards [haar_coordinates_le_one k] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => sq_nonneg _)]
  exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (weighted_sum_unit (c j) z hz) 2)

private theorem haar_cross_int {m d p : ℕ} (k : Fin m) (l : Fin d) (F : Fin p → Fin m → Fin d → ℂ) :
    Integrable (fun z : (Fin m → ℂ) × (Fin d → ℂ) => ∏ j, crossWeight (F j) z.1 z.2)
      ((gkktHaarVectorLaw k).prod (gkktHaarVectorLaw l)) := by
  let : IsProbabilityMeasure (gkktHaarVectorLaw k) := ⟨gkkt_haar_vector_univ k⟩
  let : IsProbabilityMeasure (gkktHaarVectorLaw l) := ⟨gkkt_haar_vector_univ l⟩
  have hc : Continuous (fun z : (Fin m → ℂ) × (Fin d → ℂ) => ∏ j, crossWeight (F j) z.1 z.2) := by
    apply continuous_finsetProd
    intro j _
    unfold crossWeight linearWeight
    apply Continuous.pow _ _
    apply Continuous.norm
    exact continuous_finsetSum _ fun b _ => (continuous_finsetSum _ fun a _ =>
      continuous_const.mul ((continuous_apply a).comp continuous_fst)).mul
        ((continuous_apply b).comp continuous_snd)
  apply Integrable.of_bound hc.aestronglyMeasurable (∏ j, (∑ b, ∑ a, ‖F j a b‖) ^ 2)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (haar_coordinates_le_one k),
    Measure.quasiMeasurePreserving_snd.ae (haar_coordinates_le_one l)] with z h₁ h₂
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => sq_nonneg _)]
  apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro j _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (weighted_sum_unit (fun b => ∑ a, F j a b * z.1 a) z.2 h₂).trans
    (Finset.sum_le_sum fun b _ => weighted_sum_unit (fun a => F j a b) z.1 h₁)

/-- The product of bipartite cross-label responses on a pair of genuine
independent Haar vectors is at least the product of the two factorial
sphere coefficients times the squared effect-vector norms. -/
theorem haar_cross_moment {m d p : ℕ} (k : Fin m) (l : Fin d) (F : Fin p → Fin m → Fin d → ℂ) :
    ((m - 1).factorial : ℝ) / (m - 1 + p).factorial *
      (((d - 1).factorial : ℝ) / (d - 1 + p).factorial) *
      (∏ j, ∑ b, ∑ a, ‖F j a b‖ ^ 2) ≤
      ∫ z : (Fin m → ℂ) × (Fin d → ℂ), ∏ j, crossWeight (F j) z.1 z.2
        ∂((gkktHaarVectorLaw k).prod (gkktHaarVectorLaw l)) := by
  let : IsProbabilityMeasure (gkktHaarVectorLaw k) := ⟨gkkt_haar_vector_univ k⟩
  let : IsProbabilityMeasure (gkktHaarVectorLaw l) := ⟨gkkt_haar_vector_univ l⟩
  exact cross_moment _ _ F (by positivity) (haar_product_moment k) (haar_product_moment l)
    (haar_linear_int k) (haar_cross_int k l F)

end Qatlib.Papers.PurifyLearn24.MainResults
