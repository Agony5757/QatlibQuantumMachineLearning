/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTConditional

@[expose] public section

/-!
# Invariant labels for the HKOT pure-state observations

The actual operator error and the analyzed pure-state infidelity are jointly
measurable and invariant under simultaneous rotations fixing the input.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Matrix InnerProductSpace Submodule ContinuousLinearMap
open scoped InnerProductSpace Matrix ENNReal
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (normalized_iff_norm_toEuclidean_fromVec)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ}

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Record" => (Fin N → QState (Fin D))

/-- The actual sample operator error relative to the input projector. -/
def hkotRecordError (ψ : QState (Fin D)) (r : Record) : ℝ :=
  ‖gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)‖

/-- The actual sample operator error is measurable. -/
theorem hkot_record_error_measurable (ψ : QState (Fin D)) :
    Measurable (hkotRecordError (N := N) ψ) :=
  (hkot_raw_operator_error_continuous ψ).measurable

/-- The sample operator error is unchanged by every common input-fixing rotation. -/
theorem hkot_record_error_invariant (ψ : QState (Fin D)) (T : Vec ≃ₗᵢ[ℂ] Vec)
    (hfix : T (WithLp.toLp 2 ψ) = WithLp.toLp 2 ψ) (r : Record) :
    hkotRecordError ψ (hkotRotateRecords T r) = hkotRecordError ψ r := by
  let w : Vec := WithLp.toLp 2 ψ
  let X := gkktEstimate r - rankOne ℂ w w
  let Y := gkktEstimate (hkotRotateRecords T r) - rankOne ℂ w w
  have hrot (x : Vec) : Y (T x) = T (X x) := by
    have hI : inner ℂ w (T x) = inner ℂ w x := by
      conv_lhs => rw [← show T w = w from hfix]
      exact T.inner_map_map _ _
    have hproj : rankOne ℂ w w (T x) = T (rankOne ℂ w w x) := by
      rw [rankOne_apply, rankOne_apply, hI, map_smul, show T w = w from hfix]
    have hest : gkktEstimate (hkotRotateRecords T r) (T x) = T (gkktEstimate r x) :=
      hkot_estimator_rotation T r x
    dsimp only [X, Y]
    rw [_root_.sub_apply, _root_.sub_apply, map_sub, hproj, hest]
  change ‖Y‖ = ‖X‖
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    obtain ⟨x, rfl⟩ := T.surjective y
    simpa only [hrot, T.norm_map] using X.le_opNorm x
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa only [hrot, T.norm_map] using Y.le_opNorm (T x)

/-- The infidelity of the analyzed good top state, with a fixed failure label of one. -/
def hkotRecordInfidelity (ψ : QState (Fin D)) (hψ : Normalized ψ) (r : Record) : ℝ :=
  if hg : hkotRecordError ψ r < 1 / 2 then
    1 - ‖inner ℂ (WithLp.toLp 2 ψ : Vec)
      (hkotGoodTop (WithLp.toLp 2 ψ) ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
        (hkotGoodRecordOperator ψ ⟨r, hg⟩) : Vec)‖ ^ 2
  else 1

/-- The analyzed infidelity with its failure label is measurable. -/
theorem hkot_record_infidelity_measurable (ψ : QState (Fin D)) (hψ : Normalized ψ) :
    Measurable (hkotRecordInfidelity (N := N) ψ hψ) := by
  let w : Vec := WithLp.toLp 2 ψ
  let G := {r : Record | hkotRecordError ψ r < 1 / 2}
  have hg : MeasurableSet G := measurableSet_lt (hkot_record_error_measurable ψ) measurable_const
  have hf : Continuous (fun v : Vec => 1 - ‖inner ℂ w v‖ ^ 2) :=
    continuous_const.sub ((continuous_const.inner continuous_id).norm.pow 2)
  have ht : Measurable (fun r : G => 1 - ‖inner ℂ w
      (hkotGoodTop w ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
        (hkotGoodRecordOperator ψ r) : Vec)‖ ^ 2) :=
    hf.measurable.comp (hkot_good_record_phase_measurable ψ hψ)
  unfold hkotRecordInfidelity
  exact ht.dite (measurable_const : Measurable (fun _ : (Gᶜ : Set _) => (1 : ℝ))) hg

/-- Infidelity and the failure convention are invariant under common input-fixing rotations. -/
theorem hkot_record_infidelity_invariant (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (T : Vec ≃ₗᵢ[ℂ] Vec) (hfix : T (WithLp.toLp 2 ψ) = WithLp.toLp 2 ψ) (r : Record) :
    hkotRecordInfidelity ψ hψ (hkotRotateRecords T r) = hkotRecordInfidelity ψ hψ r := by
  have herror := hkot_record_error_invariant ψ T hfix r
  by_cases hg : hkotRecordError ψ r < 1 / 2
  · have hs : hkotRecordError ψ (hkotRotateRecords T r) < 1 / 2 := herror.trans_lt hg
    let v : Vec := hkotGoodTop (WithLp.toLp 2 ψ) ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
      (hkotGoodRecordOperator ψ ⟨r, hg⟩)
    have hrot := hkot_good_record_phase_covariant ψ hψ T hfix (⟨r, hg⟩ : HkotGoodRecord ψ N)
    have hI : inner ℂ (WithLp.toLp 2 ψ : Vec) (T v) = inner ℂ (WithLp.toLp 2 ψ : Vec) v := by
      conv_lhs => rw [← hfix]
      exact T.inner_map_map _ _
    simp only [hkotRecordInfidelity, dite_eq_left hg, dite_eq_left hs]
    change 1 - ‖inner ℂ (WithLp.toLp 2 ψ : Vec)
      (hkotGoodTop _ _ (hkotGoodRecordOperator ψ
        (hkotGoodRecordRotate ψ T hfix (⟨r, hg⟩ : HkotGoodRecord ψ N))) : Vec)‖ ^ 2 =
      1 - ‖inner ℂ (WithLp.toLp 2 ψ : Vec) v‖ ^ 2
    rw [hrot, hI]
  · have hs : ¬ hkotRecordError ψ (hkotRotateRecords T r) < 1 / 2 := by simpa only [herror] using hg
    simp only [hkotRecordInfidelity, dite_eq_right hg, dite_eq_right hs]

/-- Any measurable cut in the joint error and infidelity labels is a measurable
input-stabilizer-invariant event on the physical record. -/
theorem hkot_record_accuracy_event (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    let A := (fun r : Record => (hkotRecordError ψ r, hkotRecordInfidelity ψ hψ r)) ⁻¹' S
    MeasurableSet A ∧ HkotInvariantRecordEvent ψ A := by
  intro A
  refine ⟨((hkot_record_error_measurable ψ).prodMk (hkot_record_infidelity_measurable ψ hψ)) hS, ?_⟩
  intro T hT
  ext r
  change (hkotRecordError ψ (hkotRotateRecords T r), hkotRecordInfidelity ψ hψ (hkotRotateRecords T r)) ∈ S ↔
    (hkotRecordError ψ r, hkotRecordInfidelity ψ hψ r) ∈ S
  rw [hkot_record_error_invariant ψ T hT, hkot_record_infidelity_invariant ψ hψ T hT]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
