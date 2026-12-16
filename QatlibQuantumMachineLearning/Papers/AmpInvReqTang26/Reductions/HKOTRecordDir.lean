/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTGoodRecord
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTResidual

@[expose] public section

/-!
# Measurable orthogonal direction of the good Haar record

For Equation (20) in Proposition 2.2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
the positive-phase representative of a good record yields an
orthogonal direction. Extending this analysis function by zero gives
a measurable equivariant map on the full physical record space.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (normalized_iff_norm_toEuclidean_fromVec)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ}

local notation "Vec" => EuclideanSpace ℂ (Fin D)

/-- The analyzed residual direction of an actual record, assigned zero on bad records
and at zero residual. -/
def hkotRecordDirection (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (r : Fin N → QState (Fin D)) : Vec := by
  classical
  let w : Vec := WithLp.toLp 2 ψ
  have hw : ‖w‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ
  exact if hg : ‖gkktEstimate r - rankOne ℂ w w‖ < 1 / 2 then
    hkotResidualDirection w (hkotGoodTop w hw (hkotGoodRecordOperator ψ ⟨r, hg⟩) : Vec)
  else 0

/-- Outside the good spectral domain, the analysis direction has the agreed zero value. -/
theorem hkot_record_direction_eq_zero_of_bad (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (r : Fin N → QState (Fin D))
    (hbad : ¬ ‖gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)‖ < 1 / 2) :
    hkotRecordDirection ψ hψ r = 0 := by
  rw [hkotRecordDirection, dite_eq_right hbad]

/-- The analyzed direction is measurable on all physical records. -/
theorem hkot_record_direction_measurable (ψ : QState (Fin D)) (hψ : Normalized ψ) :
    Measurable (hkotRecordDirection (N := N) ψ hψ) := by
  classical
  let w : Vec := WithLp.toLp 2 ψ
  let G := {r : Fin N → QState (Fin D) | ‖gkktEstimate r - rankOne ℂ w w‖ < 1 / 2}
  have hg : MeasurableSet G := measurableSet_lt (hkot_raw_operator_error_continuous ψ).measurable
    measurable_const
  have hd : Measurable (hkotResidualDirection w) := by
    have hr := (hkot_residual_continuous w).measurable
    have hnorm := Complex.continuous_ofReal.measurable.comp hr.norm
    exact hnorm.inv.smul hr
  have hp := hkot_good_record_phase_measurable (N := N) ψ hψ
  have hf : Measurable (fun r : G => hkotResidualDirection w
      (hkotGoodTop w ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
        (hkotGoodRecordOperator ψ r) : Vec)) := hd.comp hp
  unfold hkotRecordDirection
  exact hf.dite (measurable_const : Measurable (fun _ : (Gᶜ : Set _) => (0 : Vec))) hg

/-- Every analyzed record direction lies in the actual input's orthogonal complement and
is either zero or unit. -/
theorem hkot_record_direction_orthogonal (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (r : Fin N → QState (Fin D)) :
    inner ℂ (WithLp.toLp 2 ψ : Vec) (hkotRecordDirection ψ hψ r) = 0 ∧
      (hkotRecordDirection ψ hψ r = 0 ∨ ‖hkotRecordDirection ψ hψ r‖ = 1) := by
  classical
  let w : Vec := WithLp.toLp 2 ψ
  have hw : ‖w‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ
  by_cases hg : ‖gkktEstimate r - rankOne ℂ w w‖ < 1 / 2
  · let u : Vec := hkotGoodTop w hw (hkotGoodRecordOperator ψ ⟨r, hg⟩)
    have heq : hkotRecordDirection ψ hψ r = hkotResidualDirection w u := by
      simp only [hkotRecordDirection, dite_eq_left hg, u, w]
    rw [heq]
    by_cases hres : hkotOrthResidual w u = 0
    · simp [hkotResidualDirection, hres]
    · have h := hkot_residual_direction_unit w u hw hres
      exact ⟨h.2, Or.inr h.1⟩
  · rw [hkot_record_direction_eq_zero_of_bad ψ hψ r hg]
    exact ⟨inner_zero_right _, Or.inl rfl⟩

/-- For any ambient input-fixing unitary isometry, rotating all measured vectors rotates
the analyzed orthogonal direction, including the zero convention. -/
theorem hkot_record_direction_covariant (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (T : Vec ≃ₗᵢ[ℂ] Vec) (hfix : T (WithLp.toLp 2 ψ) = (WithLp.toLp 2 ψ : Vec))
    (r : Fin N → QState (Fin D)) :
    hkotRecordDirection ψ hψ (fun i => WithLp.ofLp (T (WithLp.toLp 2 (r i)))) =
      T (hkotRecordDirection ψ hψ r) := by
  classical
  let w : Vec := WithLp.toLp 2 ψ
  let s : Fin N → QState (Fin D) := fun i => WithLp.ofLp (T (WithLp.toLp 2 (r i)))
  have hw : ‖w‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ
  change hkotRecordDirection ψ hψ s = T (hkotRecordDirection ψ hψ r)
  by_cases hr : ‖gkktEstimate r - rankOne ℂ w w‖ < 1 / 2
  · let rr : HkotGoodRecord ψ N := ⟨r, hr⟩
    let rs := hkotGoodRecordRotate ψ T hfix rr
    have hs : ‖gkktEstimate s - rankOne ℂ w w‖ < 1 / 2 := rs.property
    have hrot := hkot_good_record_phase_covariant ψ hψ T hfix rr
    have hright : hkotRecordDirection ψ hψ r =
        hkotResidualDirection w (hkotGoodTop w hw (hkotGoodRecordOperator ψ rr) : Vec) := by
      simp only [hkotRecordDirection, w, dite_eq_left hr, rr]
    have hleft : hkotRecordDirection ψ hψ s =
        hkotResidualDirection w (hkotGoodTop w hw (hkotGoodRecordOperator ψ rs) : Vec) := by
      simp only [hkotRecordDirection, w, dite_eq_left hs]
      rfl
    rw [hleft, hright, hrot]
    exact hkot_residual_direction_covariant w _ T hfix
  · have hs : ¬ ‖gkktEstimate s - rankOne ℂ w w‖ < 1 / 2 := by
      intro hg
      have hfix' : T.symm w = w :=
        (congrArg T.symm (show T w = w from hfix)).symm.trans (T.symm_apply_apply _)
      let rr := hkotGoodRecordRotate ψ T.symm hfix' (⟨s, hg⟩ : HkotGoodRecord ψ N)
      have hr' : rr.val = r := by
        funext i
        change WithLp.ofLp (T.symm (WithLp.toLp 2 (s i))) = r i
        simp only [s, WithLp.toLp_ofLp, T.symm_apply_apply, WithLp.ofLp_toLp]
      exact hr (hr' ▸ rr.property)
    rw [hkot_record_direction_eq_zero_of_bad ψ hψ r hr,
      hkot_record_direction_eq_zero_of_bad ψ hψ s hs, map_zero]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
