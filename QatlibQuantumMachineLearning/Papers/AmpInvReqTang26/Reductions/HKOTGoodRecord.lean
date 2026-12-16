/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTProjTop
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTEstimateCov
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRawCopies

@[expose] public section

/-!
# Spectral output on the actual good Haar tomography records

The physical records of Proposition 2.2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
give an estimate-only projective output and a positive input-phase
representative on the good event. The representative and projective
output are continuous there. Rotations fixing the input preserve the
good event and rotate the representative.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped BigOperators InnerProductSpace
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (normalized_iff_norm_toEuclidean_fromVec)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ}

local notation "Vec" => EuclideanSpace ℂ (Fin D)

/-- The record domain on which the largest eigendirection is simple. -/
abbrev HkotGoodRecord (ψ : QState (Fin D)) (N : ℕ) :=
  {r : Fin N → QState (Fin D) // ‖gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)‖ < 1 / 2}

/-- The actual sample-based operator estimator is continuous in the observed vectors. -/
theorem hkot_record_estimator_continuous : Continuous (fun r : Fin N → QState (Fin D) => gkktEstimate r) := by
  have hp : Continuous (fun v : QState (Fin D) => (WithLp.toLp 2 v : Vec)) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => ℂ)).symm.continuous
  have hr := hkot_rankOne_continuous.comp hp
  have ht : Continuous (gkktSampleTerm (D := D)) := by
    unfold gkktSampleTerm
    exact (hr.const_smul (↑((D : ℝ) + 1) : ℂ)).sub continuous_const
  have hs : Continuous (fun r : Fin N → QState (Fin D) => ∑ i, gkktSampleTerm (r i)) :=
    continuous_finsetSum _ (fun i _ => ht.comp (continuous_apply i))
  exact hs.const_smul (↑((N : ℝ)⁻¹) : ℂ)

/-- The actual good record determines a good operator together with its domain proofs. -/
def hkotGoodRecordOperator (ψ : QState (Fin D)) (r : HkotGoodRecord ψ N) :
    HkotGoodOperator (WithLp.toLp 2 ψ) :=
  ⟨gkktEstimate r.val, gkkt_estimate_symmetric r.val, r.property⟩

/-- Passing from good Haar records to their good estimated operators is continuous. -/
theorem hkot_good_record_operator_continuous (ψ : QState (Fin D)) :
    Continuous (hkotGoodRecordOperator (N := N) ψ) :=
  (hkot_record_estimator_continuous.comp continuous_subtype_val).subtype_mk _

/-- The positive input-phase representative is a continuous function of the actual good
Haar records. -/
theorem hkot_good_record_phase_continuous (ψ : QState (Fin D)) (hψ : Normalized ψ) :
    Continuous (fun r : HkotGoodRecord ψ N =>
      (hkotGoodTop (WithLp.toLp 2 ψ) ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
        (hkotGoodRecordOperator ψ r) : Vec)) :=
  (continuous_subtype_val.comp (hkot_good_top_continuous _ _)).comp
    (hkot_good_record_operator_continuous ψ)

/-- The analyzed phase representative is measurable on the actual good record domain. -/
theorem hkot_good_record_phase_measurable (ψ : QState (Fin D)) (hψ : Normalized ψ) :
    Measurable (fun r : HkotGoodRecord ψ N =>
      (hkotGoodTop (WithLp.toLp 2 ψ) ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
        (hkotGoodRecordOperator ψ r) : Vec)) :=
  (hkot_good_record_phase_continuous ψ hψ).measurable

/-- The estimate-only top projector is continuous on the good record domain, with any fixed
unit witness independent from the input. -/
theorem hkot_good_record_projector_continuous (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (u : Vec) (hu : ‖u‖ = 1) :
    Continuous (fun r : HkotGoodRecord ψ N =>
      hkotTopProjector (gkktEstimate r.val) (gkkt_estimate_symmetric r.val) u hu) := by
  let F (A : HkotGoodOperator (WithLp.toLp 2 ψ)) : Vec →L[ℂ] Vec :=
    hkotTopProjector A.val A.property.1 u hu
  have hn : ‖(WithLp.toLp 2 ψ : Vec)‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ
  have hs : Continuous F := hkot_top_projector_continuous_good (WithLp.toLp 2 ψ : Vec) hn u hu
  have heq : (fun r : HkotGoodRecord ψ N =>
      hkotTopProjector (gkktEstimate r.val) (gkkt_estimate_symmetric r.val) u hu) =
      F ∘ hkotGoodRecordOperator ψ := by
    funext r
    rfl
  rw [heq]
  exact hs.comp (hkot_good_record_operator_continuous (N := N) ψ)

/-- The estimate-only top projector on the physical good event is measurable in the
operator-norm Borel space. -/
theorem hkot_good_record_projector_measurable (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (u : Vec) (hu : ‖u‖ = 1) :
    @Measurable (HkotGoodRecord ψ N) (Vec →L[ℂ] Vec) inferInstance (borel _)
      (fun r => hkotTopProjector (gkktEstimate r.val) (gkkt_estimate_symmetric r.val) u hu) := by
  let : MeasurableSpace (Vec →L[ℂ] Vec) := borel _
  let : BorelSpace (Vec →L[ℂ] Vec) := ⟨rfl⟩
  exact (hkot_good_record_projector_continuous ψ hψ u hu).measurable

/-- Applying the same isometry fixing the input to every measured basis vector transports a
good record into the good domain. -/
def hkotGoodRecordRotate (ψ : QState (Fin D)) (T : Vec ≃ₗᵢ[ℂ] Vec)
    (hfix : T (WithLp.toLp 2 ψ) = (WithLp.toLp 2 ψ : Vec))
    (r : HkotGoodRecord ψ N) : HkotGoodRecord ψ N := by
  let s : Fin N → QState (Fin D) := fun i => WithLp.ofLp (T (WithLp.toLp 2 (r.val i)))
  let w : Vec := WithLp.toLp 2 ψ
  let X := gkktEstimate r.val - rankOne ℂ w w
  let Y := gkktEstimate s - rankOne ℂ w w
  have hproj (x : Vec) : rankOne ℂ w w (T x) = T (rankOne ℂ w w x) := by
    have hI : inner ℂ w (T x) = inner ℂ w x := by
      conv_lhs => rw [← show T w = w from hfix]
      exact T.inner_map_map _ _
    rw [rankOne_apply, rankOne_apply, hI, map_smul, show T w = w from hfix]
  have hrot (x : Vec) : Y (T x) = T (X x) := by
    dsimp only [X, Y]
    rw [sub_apply, sub_apply, map_sub, hproj, hkot_estimator_rotation T r.val x]
  have hnorm : ‖Y‖ ≤ ‖X‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    obtain ⟨x, rfl⟩ := T.surjective y
    simp only [hrot, T.norm_map]
    exact X.le_opNorm x
  exact ⟨s, hnorm.trans_lt r.property⟩

/-- The actual phase representative rotates equivariantly on the good outcome event. -/
theorem hkot_good_record_phase_covariant (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (T : Vec ≃ₗᵢ[ℂ] Vec) (hfix : T (WithLp.toLp 2 ψ) = (WithLp.toLp 2 ψ : Vec))
    (r : HkotGoodRecord ψ N) :
    (hkotGoodTop (WithLp.toLp 2 ψ) ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
      (hkotGoodRecordOperator ψ (hkotGoodRecordRotate ψ T hfix r)) : Vec) =
        T (hkotGoodTop (WithLp.toLp 2 ψ) ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
          (hkotGoodRecordOperator ψ r) : Vec) :=
  hkot_good_top_covariant (WithLp.toLp 2 ψ) ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
    (hkotGoodRecordOperator ψ r) (hkotGoodRecordOperator ψ (hkotGoodRecordRotate ψ T hfix r)) T
    hfix (hkot_estimator_rotation T r.val)

/-- The strict simple-top event contains the raw good-infidelity event whenever the target
infidelity is strictly smaller than one. -/
theorem hkot_simple_top_good_mass (D : ℕ) (k : Fin D) (ψ : QState (Fin D))
    (hψ : Normalized ψ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    let N := hkotRawCopyCount D ε
    1 - Real.exp (-5 * (D : ℝ)) ≤
      (Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)).real
        {r : Fin N → QState (Fin D) |
          ‖gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)‖ < 1 / 2} := by
  intro N
  let μ := gkktHaarMeasurementLaw ψ
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  let ν := Measure.pi (fun _ : Fin N => μ)
  have hs : Real.sqrt ε / 2 < 1 / 2 := by
    have h := Real.sqrt_lt_sqrt hε.le hε'
    rw [Real.sqrt_one] at h
    linarith
  refine (hkot_raw_operator_good_mass D k ψ hψ hε hε'.le).trans ?_
  exact measureReal_mono (fun _ h => h.trans_lt hs) (measure_ne_top ν _)

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
